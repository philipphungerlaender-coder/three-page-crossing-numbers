import BookCrossing.Near.Cyc
import BookCrossing.Near.Basic
/-!
# Rotating a drawing

Rotating the circle does not change the crossings.
-/
namespace BookCrossing.Struct
open BookCrossing

theorem alternate_turn {Z z x y u v : Nat} (hz : z < Z) (hx : x < Z) (hy : y < Z) (hu : u < Z) (hv : v < Z) :
    Alternate (turn Z z x) (turn Z z y) (turn Z z u) (turn Z z v) ↔ Alternate x y u v := by
  have tx := turn_lt hz hx
  by_cases h1 : x = y
  · subst h1; unfold Alternate; simp only [Nat.min_self, Nat.max_self]; omega
  by_cases h2 : u = x
  · subst h2; unfold Alternate; omega
  by_cases h3 : u = y
  · subst h3; unfold Alternate; omega
  by_cases h4 : v = x
  · subst h4; unfold Alternate; omega
  by_cases h5 : v = y
  · subst h5; unfold Alternate; omega
  have i : ∀ {p q}, p < Z → q < Z → p ≠ q → turn Z z p ≠ turn Z z q := fun hp hq h e => h (turn_inj hz hp hq e)
  rw [alternate_iff h1 h2 h3 h4 h5, alternate_iff (i hx hy h1) (i hu hx h2) (i hu hy h3) (i hv hx h4) (i hv hy h5), turn_cyc hz hx hu hy, turn_cyc hz hx hv hy]

section
variable {m n k : Nat}
/-- a number larger than all positions -/
def big (D : BookDrawing m n k) : Nat := sumFin m D.a + sumFin n D.b + 1
theorem a_lt_big (D : BookDrawing m n k) (i : Fin m) : D.a i < big D := by have := single_le D.a i; unfold big; omega
theorem b_lt_big (D : BookDrawing m n k) (p : Fin n) : D.b p < big D := by have := single_le D.b p; unfold big; omega
/-- the drawing after a rotation that moves the position `z` to `0` -/
def rotate (D : BookDrawing m n k) (z : Nat) (hz : z < big D) : BookDrawing m n k where
  a := fun i => turn (big D) z (D.a i)
  b := fun p => turn (big D) z (D.b p)
  a_inj := fun i j h => D.a_inj i j (turn_inj hz (a_lt_big D i) (a_lt_big D j) h)
  b_inj := fun i j h => D.b_inj i j (turn_inj hz (b_lt_big D i) (b_lt_big D j) h)
  ab := fun i p h => D.ab i p (turn_inj hz (a_lt_big D i) (b_lt_big D p) h)
  page := D.page
theorem crossings_rotate (D : BookDrawing m n k) (z : Nat) (hz : z < big D) : crossings (rotate D z hz) = crossings D := by
  unfold crossings
  refine sumFin_congr fun p => sumFin_congr fun q => ?_
  by_cases h : p < q
  · simp only [h, ite_true]
    refine sumFin_congr fun i => sumFin_congr fun j => ?_
    have e : ((rotate D z hz).page i p = (rotate D z hz).page j q ∧ Alternate ((rotate D z hz).a i) ((rotate D z hz).b p) ((rotate D z hz).a j) ((rotate D z hz).b q)) ↔
        (D.page i p = D.page j q ∧ Alternate (D.a i) (D.b p) (D.a j) (D.b q)) :=
      and_congr Iff.rfl (alternate_turn hz (a_lt_big D i) (b_lt_big D p) (a_lt_big D j) (b_lt_big D q))
    simp only [e]
  · simp only [h, ite_false]
end
end BookCrossing.Struct
