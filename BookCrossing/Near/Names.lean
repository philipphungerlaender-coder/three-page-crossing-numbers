import BookCrossing.Near.Basic
import BookCrossing.Stable.Almost
/-!
# Almost all parts are normal with all names

`Odd C`: for some names of the pages and of the vertices, the drawing `C` of `K_{3,4}` is not normal. This is rare as well.
-/
namespace BookCrossing.Struct
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Stable

def Odd (C : Cf) : Prop := ∃ p q, p < 3 ∧ q < 3 ∧ p ≠ q ∧ ∃ s0 s1 s2, P3 s0 s1 s2 ∧ ∃ t0 t1 t2 t3, P4 t0 t1 t2 t3 ∧ NormalC ((C.pg (rn p q)).re (e3 s0 s1 s2) (e4 t0 t1 t2 t3)) = false
theorem not_odd {C : Cf} (h : ¬ Odd C) {p q s0 s1 s2 t0 t1 t2 t3 : Nat} (hp : p < 3) (hq : q < 3) (hpq : p ≠ q) (hs : P3 s0 s1 s2) (ht : P4 t0 t1 t2 t3) :
    NormalC ((C.pg (rn p q)).re (e3 s0 s1 s2) (e4 t0 t1 t2 t3)) = true := by
  cases e : NormalC ((C.pg (rn p q)).re (e3 s0 s1 s2) (e4 t0 t1 t2 t3))
  · exact absurd ⟨p, q, hp, hq, hpq, s0, s1, s2, hs, t0, t1, t2, t3, ht, e⟩ h
  · rfl
def namesL : List (Nat × Nat) := [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]
theorem rare_odd : Rare Odd := by
  have h1 : Rare fun C => ∃ r, r ∈ namesL ∧ ∃ L, L ∈ perms3 ∧ ∃ M, M ∈ perms4 ∧ NormalC ((C.pg (rn r.1 r.2)).re (e3 (ent L 0) (ent L 1) (ent L 2)) (e4 (ent M 0) (ent M 1) (ent M 2) (ent M 3))) = false := by
    refine Rare.list _ _ fun r hr => Rare.list _ _ fun L hL => Rare.list _ _ fun M hM => ?_
    have hr' : r.1 < 3 ∧ r.2 < 3 ∧ r.1 ≠ r.2 := by
      have : ∀ r, r ∈ namesL → r.1 < 3 ∧ r.2 < 3 ∧ r.1 ≠ r.2 := by decide
      exact this r hr
    exact (rare_not_normal.re (perms3_ok L hL) (perms4_ok M hM)).pg hr'.1 hr'.2.1 hr'.2.2
  refine h1.mono ?_
  rintro C - ⟨p, q, hp, hq, hpq, s0, s1, s2, hs, t0, t1, t2, t3, ht, h⟩
  refine ⟨(p, q), ?_, [s0, s1, s2], mem_perms3 hs, [t0, t1, t2, t3], P4_mem ht, h⟩
  have hp' : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  have hq' : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  rcases hp' with rfl | rfl | rfl <;> rcases hq' with rfl | rfl | rfl <;> first | exact absurd rfl hpq | decide

section
variable {m n : Nat} (D : BookDrawing m n 3)
/-- number of fourth vertices for which the tuple is odd -/
noncomputable def od (x0 x1 x2 : Fin m) (y0 y1 y2 : Fin n) : Nat := cn fun y3 => Odd (pull D (e3 x0 x1 x2) (e4 y0 y1 y2 y3))
noncomputable def sumOdd : Nat := sumFin m fun x0 => sumFin m fun x1 => sumFin m fun x2 => sumFin n fun y0 => sumFin n fun y1 => sumFin n fun y2 => od D x0 x1 x2 y0 y1 y2
theorem sumOdd_eq : (sumOdd D : Int) = Stable.cnt D Odd := by
  have h : ∀ i0 i1 i2 j0 j1 j2 j3, ((@ite Nat (Odd (pull D (e3 i0 i1 i2) (e4 j0 j1 j2 j3))) (Classical.propDecidable _) 1 0 : Nat) : Int) = ind (Odd (pull D (e3 i0 i1 i2) (e4 j0 j1 j2 j3))) := by
    intro i0 i1 i2 j0 j1 j2 j3
    by_cases e : Odd (pull D (e3 i0 i1 i2) (e4 j0 j1 j2 j3))
    · rw [ind_true e]; simp [e]
    · rw [ind_false e]; simp [e]
  unfold sumOdd od cn Stable.cnt SS S4 S3
  simp only [sumFin, sum_eq_lsum, h]
theorem few_odd (K : Nat) : ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → ∀ D : BookDrawing m n 3, crossings D ≤ U m n → K * sumOdd D ≤ m * m * m * (n * n * n * n) := by
  obtain ⟨N, hN⟩ := rare_odd K
  refine ⟨N, fun m n hm hn D hD => ?_⟩
  have h := hN m n hm hn D hD
  rw [← sumOdd_eq] at h
  have e : tot m n = ((m * m * m * (n * n * n * n) : Nat) : Int) := by
    unfold tot; simp only [Int.natCast_mul]
  rw [e] at h
  exact_mod_cast h

/-- the sum of the numbers of odd pairs over the four ways to exchange one of the first three vertices or none -/
noncomputable def phi (t0 : Fin m) (w0 : Fin n) (t1 t2 : Fin m) (w1 w2 : Fin n) : Nat :=
  (sumFin m fun x => od D x t1 t2 w0 w1 w2) + (sumFin m fun x => od D t0 x t2 w0 w1 w2) + (sumFin m fun x => od D t0 t1 x w0 w1 w2) + m * od D t0 t1 t2 w0 w1 w2
theorem sum_phi : (sumFin m fun t0 => sumFin n fun w0 => sumFin m fun t1 => sumFin m fun t2 => sumFin n fun w1 => sumFin n fun w2 => phi D t0 w0 t1 t2 w1 w2) = 4 * (m * sumOdd D) := by
  let G := fun x0 x1 x2 : Fin m => sumFin n fun y0 => sumFin n fun y1 => sumFin n fun y2 => od D x0 x1 x2 y0 y1 y2
  have hG : sumOdd D = sumFin m fun x0 => sumFin m fun x1 => sumFin m fun x2 => G x0 x1 x2 := rfl
  have e1 : ∀ F : Fin m → Fin n → Fin n → Fin n → Nat, (sumFin n fun y0 => sumFin n fun y1 => sumFin n fun y2 => sumFin m fun x => F x y0 y1 y2) = sumFin m fun x => sumFin n fun y0 => sumFin n fun y1 => sumFin n fun y2 => F x y0 y1 y2 := by
    intro F
    rw [sumFin_congr fun y0 => sumFin_congr fun y1 => sumFin_comm n m fun y2 x => F x y0 y1 y2, sumFin_congr fun y0 => sumFin_comm n m fun y1 x => sumFin n fun y2 => F x y0 y1 y2,
      sumFin_comm n m fun y0 x => sumFin n fun y1 => sumFin n fun y2 => F x y0 y1 y2]
  have e2 : ∀ t0 t1 t2 : Fin m, (sumFin n fun w0 => sumFin n fun w1 => sumFin n fun w2 => phi D t0 w0 t1 t2 w1 w2) =
      (sumFin m fun x => G x t1 t2) + (sumFin m fun x => G t0 x t2) + (sumFin m fun x => G t0 t1 x) + m * G t0 t1 t2 := by
    intro t0 t1 t2
    unfold phi
    simp only [sumFin_add, sum_mul]
    rw [e1 fun x y0 y1 y2 => od D x t1 t2 y0 y1 y2, e1 fun x y0 y1 y2 => od D t0 x t2 y0 y1 y2, e1 fun x y0 y1 y2 => od D t0 t1 x y0 y1 y2]
  have e3 : (sumFin m fun t0 => sumFin n fun w0 => sumFin m fun t1 => sumFin m fun t2 => sumFin n fun w1 => sumFin n fun w2 => phi D t0 w0 t1 t2 w1 w2) =
      sumFin m fun t0 => sumFin m fun t1 => sumFin m fun t2 => sumFin n fun w0 => sumFin n fun w1 => sumFin n fun w2 => phi D t0 w0 t1 t2 w1 w2 := by
    refine sumFin_congr fun t0 => ?_
    rw [sumFin_comm n m fun w0 t1 => sumFin m fun t2 => sumFin n fun w1 => sumFin n fun w2 => phi D t0 w0 t1 t2 w1 w2]
    refine sumFin_congr fun t1 => ?_
    rw [sumFin_comm n m fun w0 t2 => sumFin n fun w1 => sumFin n fun w2 => phi D t0 w0 t1 t2 w1 w2]
  rw [e3]
  simp only [e2, sumFin_add, sum_mul, sum_const]
  have f1 : (sumFin m fun t1 => sumFin m fun t2 => sumFin m fun x => G x t1 t2) = sumOdd D := by
    rw [sumFin_congr fun t1 => sumFin_comm m m fun t2 x => G x t1 t2, sumFin_comm m m fun t1 x => sumFin m fun t2 => G x t1 t2]; rfl
  have f2 : (sumFin m fun t0 => sumFin m fun t2 => sumFin m fun x => G t0 x t2) = sumOdd D := by
    rw [sumFin_congr fun t0 => sumFin_comm m m fun t2 x => G t0 x t2]; rfl
  have f3 : (sumFin m fun t0 => sumFin m fun t1 => sumFin m fun x => G t0 t1 x) = sumOdd D := rfl
  rw [f1, f2, f3]
  omega
end
end BookCrossing.Struct
