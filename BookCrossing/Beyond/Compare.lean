import BookCrossing.Beyond.Core
/-! The comparison of the kinds of the vertices at the two ends of an edge. -/
namespace BookCrossing.Beyond
open BookCrossing.Every BookCrossing.Order

theorem ad_abs (a b : Nat) : -((ad a b : Nat) : Int) ≤ (a : Int) - b ∧ (a : Int) - b ≤ (ad a b : Nat) := by unfold ad; omega
/-- sum of the signs of the `s` vertices behind `x` and the `s` vertices before `y` -/
def ends (L : Nat) (e : Nat → Int) (s x y : Nat) : Int := S L (fun x' => next s x x' * e x') + S L fun y' => next s y' y * e y'
/-- deviation of the numbers of edges behind `x` -/
def devI (L ρ : Nat) (R : Nat → Nat → Nat) (s x : Nat) : Nat := sumN L fun x' => next s x x' * ad (sumN L (R x')) ρ
/-- deviation of the numbers of edges before `y` -/
def devJ (L ρ : Nat) (R : Nat → Nat → Nat) (s y : Nat) : Nat := sumN L fun y' => next s y' y * ad (col L R y') ρ

section
variable {L ρ : Nat}
/-- a weighted sum over a window, compared with the weight `ρ` -/
theorem window_dev (w d : Nat → Nat) (hw : ∀ i, w i ≤ 1) {s : Nat} (hs : sumN L w = s) :
    -((sumN L fun i => w i * ad (d i) ρ : Nat) : Int) ≤ S L (fun i => (w i : Int) * d i) - ρ * s ∧ S L (fun i => (w i : Int) * d i) - ρ * s ≤ (sumN L fun i => w i * ad (d i) ρ : Nat) := by
  have e : S L (fun i => (w i : Int) * d i) - ρ * s = S L fun i => (w i : Int) * ((d i : Int) - ρ) := by
    rw [← hs, ← S_cast w L, ← S_mul, ← S_sub]
    exact S_ext (fun i => by grind) L
  rw [e]
  refine S_bd fun i _ => ?_
  have h := ad_abs (d i) ρ
  rcases bit_cases (hw i) with h1 | h1 <;> rw [h1] <;> omega
/-- the same with signs -/
theorem window_sign {e : Nat → Int} (he : ∀ x, e x = 1 ∨ e x = -1) (w d : Nat → Nat) (hw : ∀ i, w i ≤ 1) :
    -((sumN L fun i => w i * ad (d i) ρ : Nat) : Int) ≤ ρ * S L (fun i => w i * e i) - S L (fun i => (w i : Int) * (e i * d i)) ∧
    ρ * S L (fun i => w i * e i) - S L (fun i => (w i : Int) * (e i * d i)) ≤ (sumN L fun i => w i * ad (d i) ρ : Nat) := by
  have e1 : ρ * S L (fun i => w i * e i) - S L (fun i => (w i : Int) * (e i * d i)) = S L fun i => (w i : Int) * (e i * ((ρ : Int) - d i)) := by
    rw [← S_mul, ← S_sub]
    exact S_ext (fun i => by grind) L
  rw [e1]
  refine S_bd fun i _ => ?_
  have h := ad_abs (d i) ρ
  rcases bit_cases (hw i) with h1 | h1 <;> rcases he i with h2 | h2 <;> rw [h1, h2] <;> omega
/-- the difference of two sums over the entries behind two positions -/
theorem behind_diff (s x : Nat) (F : Nat → Nat → Int) : S2 L (fun x' y' => if x < x' then F x' y' else 0) - S2 L (fun x' y' => if x + s < x' then F x' y' else 0) = S L fun x' => (next s x x' : Int) * S L (F x') := by
  rw [← S2_sub]
  refine S2_rows L _ F (fun x' => (next s x x' : Int)) fun x' y' => ?_
  unfold next
  by_cases c1 : x < x' <;> by_cases c2 : x + s < x'
  · rw [ite_eq_left c1, ite_eq_left c2, ite_eq_right (by omega)]; simp
  · rw [ite_eq_left c1, ite_eq_right c2, ite_eq_left (by omega)]; simp
  · omega
  · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right (by omega)]; simp
theorem S2_comm (F : Nat → Nat → Int) : S2 L F = S2 L fun x y => F y x := S_comm F L L
theorem before_diff {s y : Nat} (h : s ≤ y) (F : Nat → Nat → Int) : S2 L (fun x' y' => if y' < y then F x' y' else 0) - S2 L (fun x' y' => if y' < y - s then F x' y' else 0) = S L fun y' => (next s y' y : Int) * S L fun x' => F x' y' := by
  rw [← S2_sub, S2_comm]
  refine S2_rows L _ (fun y' x' => F x' y') (fun y' => (next s y' y : Int)) fun y' x' => ?_
  unfold next
  by_cases c1 : y' < y <;> by_cases c2 : y' < y - s
  · rw [ite_eq_left c1, ite_eq_left c2, ite_eq_right (by omega)]; simp
  · rw [ite_eq_left c1, ite_eq_right c2, ite_eq_left (by omega)]; simp
  · omega
  · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right (by omega)]; simp
end

section
variable {L ρ : Nat} {R : Nat → Nat → Nat} {e : Nat → Int} (he : ∀ x, e x = 1 ∨ e x = -1) (hR : ∀ x y, R x y ≠ 0 → e x + e y = 0)
include he hR
theorem compare_ends {s x y : Nat} (y₁ : Nat) (hx : x + s < L) (hy : s ≤ y) (hy' : y < L) :
    -((2 * devI L ρ R s x + 2 * devJ L ρ R s y + 2 * kap L R x y + 2 * kap L R (x + s) y₁ : Nat) : Int) ≤ ρ * ends L e s x y ∧
    ρ * ends L e s x y ≤ (2 * devI L ρ R s x + 2 * devJ L ρ R s y + 2 * kap L R x y + 2 * kap L R (x + s) y₁ : Nat) := by
  have h1 := quad_sign he hR x y (L := L)
  have h2 := quad_sign he hR (x + s) y₁ (L := L)
  have h3 := quad_count (L := L) (R := R) x y
  have h4 := quad_count (L := L) (R := R) (x + s) y₁
  have d1 := behind_diff (L := L) s x fun x' y' => (R x' y' : Int) * e x'
  have d2 := before_diff (L := L) hy fun x' y' => (R x' y' : Int) * e y'
  have d3 := behind_diff (L := L) s x fun x' y' => (R x' y' : Int)
  have d4 := before_diff (L := L) hy fun x' y' => (R x' y' : Int)
  have r1 : ∀ x', S L (fun y' => (R x' y' : Int) * e x') = e x' * (sumN L (R x') : Nat) := fun x' => by
    rw [S_mul_right, S_cast, Int.mul_comm]
  have r2 : ∀ y', S L (fun x' => (R x' y' : Int) * e y') = e y' * (col L R y' : Nat) := fun y' => by
    rw [S_mul_right, S_cast (fun x' => R x' y') L, Int.mul_comm]; rfl
  have r3 : ∀ x', S L (fun y' => (R x' y' : Int)) = (sumN L (R x') : Nat) := fun x' => S_cast (R x') L
  have r4 : ∀ y', S L (fun x' => (R x' y' : Int)) = (col L R y' : Nat) := fun y' => S_cast (fun x' => R x' y') L
  simp only [r1] at d1
  simp only [r2] at d2
  simp only [r3] at d3
  simp only [r4] at d4
  have w1 := window_dev (L := L) (ρ := ρ) (next s x) (fun x' => sumN L (R x')) (next_le s x) (next_right_eq hx)
  have w2 := window_dev (L := L) (ρ := ρ) (fun y' => next s y' y) (col L R) (fun y' => next_le s y' y) (next_left_eq hy hy')
  have w3 := window_sign (L := L) (ρ := ρ) he (next s x) (fun x' => sumN L (R x')) (next_le s x)
  have w4 := window_sign (L := L) (ρ := ρ) he (fun y' => next s y' y) (col L R) fun y' => next_le s y' y
  have st := strip (L := L) (R := R) he y₁ (y - s) (kap L R x y + kap L R (x + s) y₁ + devI L ρ R s x + devJ L ρ R s y : Nat) (by unfold devI devJ; omega) (by unfold devI devJ; omega)
  unfold ends
  rw [Int.mul_add]
  unfold devI devJ at *
  omega
end
end BookCrossing.Beyond
