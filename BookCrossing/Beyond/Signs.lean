import BookCrossing.Beyond.Heights
/-! Sequences of signs on a circle: the signs behind a random position cannot fit to the signs before another random position. -/
namespace BookCrossing.Beyond
open BookCrossing.Every BookCrossing.Order

/-! ## Sums of integers -/
theorem S_period {F : Nat → Int} {L : Nat} (h : ∀ x, F (x + L) = F x) : ∀ c, S L (fun x => F (x + c)) = S L F
  | 0 => rfl
  | c + 1 => by
    have ih := S_period h c
    have h1 := S_succ' (fun x => F (x + c)) L
    have h2 : S L (fun x => F (x + 1 + c)) = S L fun x => F (x + (c + 1)) := S_ext (fun x => by rw [show x + 1 + c = x + (c + 1) by omega]) L
    rw [S_succ, h2, ih, Nat.zero_add, Nat.add_comm L c, h] at h1
    omega
theorem S_rev (F : Nat → Int) : ∀ n, S n (fun i => F (n - 1 - i)) = S n F
  | 0 => rfl
  | n + 1 => by
    rw [S_succ', S_succ, ← S_rev F n, Int.add_comm]
    congr 1
    exact S_congr fun i hi => by rw [show n + 1 - 1 - (i + 1) = n - 1 - i by omega]
/-- a sum over a window -/
theorem S_window (F : Nat → Int) (w : Nat → Nat) {L a l : Nat} (h : a + l ≤ L) (hw : ∀ i, w i = if a ≤ i ∧ i < a + l then 1 else 0) : S L (fun i => (w i : Int) * F i) = S l fun i => F (a + i) := by
  obtain ⟨c, rfl⟩ : ∃ c, L = a + l + c := ⟨L - (a + l), by omega⟩
  rw [S_append, S_append, S_eq_zero (n := a) fun i hi => by rw [hw, ite_eq_right (by omega)]; simp, S_eq_zero (n := c) fun i _ => by rw [hw, ite_eq_right (by omega)]; simp, Int.zero_add, Int.add_zero]
  exact S_congr fun i hi => by rw [hw, ite_eq_left (by omega)]; simp
theorem S_natAbs (F : Nat → Int) : ∀ n, (S n F).natAbs ≤ sumN n fun i => (F i).natAbs
  | 0 => Nat.le_refl _
  | n + 1 => by
    have h := S_natAbs F n
    rw [S_succ]; simp only [sumN]; omega

/-- the sign of a vertex -/
def sg (β : Nat → Nat) (x : Nat) : Int := if β x = 1 then 1 else -1
theorem sg_cases (β : Nat → Nat) (x : Nat) : sg β x = 1 ∨ sg β x = -1 := by unfold sg; split; exact Or.inl rfl; exact Or.inr rfl
/-- the sum of the first `t` signs -/
def ht (β : Nat → Nat) (t : Nat) : Int := S t (sg β)
/-- the sum of the `s` signs behind `x` -/
def Dp (β : Nat → Nat) (s x : Nat) : Int := S s fun i => sg β (x + (i + 1))
/-- the sum of the `s` signs before `y` -/
def Dm (β : Nat → Nat) (L s y : Nat) : Int := S s fun i => sg β (y + (L - (i + 1)))

section
variable {β : Nat → Nat} (hβ : ∀ x, β x ≤ 1)
include hβ
theorem sg_ne (x y : Nat) : sg β x * sg β y = 1 - 2 * (ne01 β x y : Nat) := by
  have h1 := hβ x
  have h2 := hβ y
  unfold sg ne01
  by_cases c1 : β x = 1 <;> by_cases c2 : β y = 1
  · rw [ite_eq_left c1, ite_eq_left c2, ite_eq_left (by omega)]; rfl
  · rw [ite_eq_left c1, ite_eq_right c2, ite_eq_right (by omega)]; rfl
  · rw [ite_eq_right c1, ite_eq_left c2, ite_eq_right (by omega)]; rfl
  · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left (by omega)]; rfl
theorem sg_add {x y : Nat} (h : β x ≠ β y) : sg β x + sg β y = 0 := by
  have h1 := hβ x
  have h2 := hβ y
  unfold sg
  by_cases c1 : β x = 1
  · rw [ite_eq_left c1, ite_eq_right (by omega)]; rfl
  · rw [ite_eq_right c1, ite_eq_left (by omega)]; rfl

variable {L : Nat} (hp : ∀ x, β (x + L) = β x) (h0 : S L (sg β) = 0)
omit hβ in
include hp in
theorem sg_per (x : Nat) : sg β (x + L) = sg β x := by unfold sg; rw [hp]
omit hβ in
include hp h0 in
theorem ht_per : ∀ t, ht β (t + L) = ht β t
  | 0 => by rw [Nat.zero_add]; exact h0
  | t + 1 => by
    have ih := ht_per t
    unfold ht at *
    rw [show t + 1 + L = t + L + 1 by omega, S_succ, S_succ, ih, sg_per hp]
omit hβ in
theorem Dp_ht (s x : Nat) : Dp β s x = ht β (x + 1 + s) - ht β (x + 1) := by
  unfold Dp ht
  rw [S_append]
  have : S s (fun i => sg β (x + (i + 1))) = S s fun i => sg β (x + 1 + i) := S_ext (fun i => by rw [show x + (i + 1) = x + 1 + i by omega]) s
  omega
omit hβ in
theorem Dm_ht {s : Nat} (hs : s ≤ L) (y : Nat) : Dm β L s y = ht β (y + L) - ht β (y + (L - s)) := by
  unfold Dm ht
  rw [show y + L = y + (L - s) + s by omega, S_append, ← S_rev (fun i => sg β (y + (L - s) + i)) s]
  have : S s (fun i => sg β (y + (L - (i + 1)))) = S s fun i => sg β (y + (L - s) + (s - 1 - i)) := S_congr fun i hi => by rw [show y + (L - (i + 1)) = y + (L - s) + (s - 1 - i) by omega]
  omega
omit hβ in
include hp h0 in
theorem Dm_shift {s : Nat} (hs : s ≤ L) (x : Nat) : Dm β L s (x + (s + 1)) = Dp β s x := by
  rw [Dm_ht hs, Dp_ht, ht_per hp h0, show x + (s + 1) + (L - s) = x + 1 + L by omega, ht_per hp h0, show x + (s + 1) = x + 1 + s by omega]
omit hβ in
include hp h0 in
theorem Dp_sum (s : Nat) : S L (Dp β s) = 0 := by
  unfold Dp
  rw [S_comm]
  exact S_eq_zero fun i _ => (S_period (sg_per hp) (i + 1)).trans h0
omit hβ in
include hp h0 in
theorem Dm_sum (s : Nat) : S L (Dm β L s) = 0 := by
  unfold Dm
  rw [S_comm]
  exact S_eq_zero fun i _ => (S_period (sg_per hp) (L - (i + 1))).trans h0
/-- the correlation of the signs at the distances `1, …, s` -/
def corr (β : Nat → Nat) (L s : Nat) : Int := S s fun i => S L fun x => sg β x * sg β (x + (i + 1))
omit hβ in
theorem corr_Dp (s : Nat) : S L (fun x => sg β x * Dp β s x) = corr β L s := by
  unfold corr Dp
  rw [S_comm]
  exact S_ext (fun x => (S_mul _ _ _).symm) L
omit hβ in
include hp in
theorem corr_Dm {s : Nat} (hs : s ≤ L) : S L (fun y => sg β y * Dm β L s y) = corr β L s := by
  unfold corr Dm
  rw [S_ext (fun y => (S_mul (sg β y) (fun i => sg β (y + (L - (i + 1)))) s).symm) L, S_comm]
  refine S_congr fun i hi => ?_
  have h1 := S_period (F := fun y => sg β y * sg β (y + (L - (i + 1)))) (L := L) (fun y => by
    rw [sg_per hp, show y + L + (L - (i + 1)) = y + (L - (i + 1)) + L by omega, sg_per hp]) (i + 1)
  rw [← h1]
  refine S_ext (fun x => ?_) L
  rw [show x + (i + 1) + (L - (i + 1)) = x + L by omega, sg_per hp, Int.mul_comm]
theorem corr_eq (s : Nat) : corr β L s = s * L - 2 * (sumN s fun i => dist β L (i + 1) : Nat) := by
  unfold corr dist
  rw [← S_cast, ← S_mul, ← S_const, ← S_sub]
  refine S_ext (fun i => ?_) s
  rw [← S_cast, ← S_mul, S_ext (fun x => sg_ne hβ x (x + (i + 1))) L, S_sub, S_const]
  omega
include h0 in
/-- the pairs of positions with different signs -/
theorem mixed_sum (f : Int) (g : Nat → Int) (hg : S L g = 0) (x : Nat) :
    (L * f - sg β x * S L fun y => sg β y * g y).natAbs ≤ 2 * sumN L fun y => ne01 β x y * (f + g y).natAbs := by
  have h1 : L * f - (sg β x * S L fun y => sg β y * g y) = S L fun y => 2 * ((ne01 β x y : Nat) * (f + g y)) := by
    have a1 : (S L fun y => 2 * (((ne01 β x y : Nat) : Int) * (f + g y))) = S L fun y => (f + g y) - (sg β x * f) * sg β y - sg β x * (sg β y * g y) := S_ext (fun y => by
      have := sg_ne hβ x y
      have e : 2 * ((ne01 β x y : Nat) : Int) = 1 - sg β x * sg β y := by omega
      rw [← Int.mul_assoc, e]; grind) L
    rw [a1, S_sub, S_sub, S_mul, S_mul, S_add, S_const, hg, h0]
    omega
  rw [h1]
  refine Nat.le_trans (S_natAbs _ L) ?_
  rw [← sumN_mul]
  refine sumN_le fun y _ => ?_
  rw [Int.natAbs_mul, Int.natAbs_mul]
  exact Nat.le_refl _
include hp h0 in
/-- **The signs behind one position and before another position.** -/
theorem signs_differ {s : Nat} (hs : s ≤ L) : (corr β L s).natAbs * dist β L (s + 1) ≤ 2 * N2 L fun x y => ne01 β x y * (Dp β s x + Dm β L s y).natAbs := by
  have h1 : (sumN L fun x => (L * Dp β s x - sg β x * corr β L s).natAbs) ≤ 2 * N2 L fun x y => ne01 β x y * (Dp β s x + Dm β L s y).natAbs := by
    unfold N2
    rw [← sumN_mul]
    refine sumN_le fun x _ => ?_
    have := mixed_sum hβ h0 (Dp β s x) (Dm β L s) (Dm_sum hp h0 s) x
    rw [corr_Dm hp hs] at this
    exact this
  have h2 : (sumN L fun y => (L * Dm β L s y - sg β y * corr β L s).natAbs) ≤ 2 * N2 L fun x y => ne01 β x y * (Dp β s x + Dm β L s y).natAbs := by
    rw [N2_comm]
    unfold N2
    rw [← sumN_mul]
    refine sumN_le fun y _ => ?_
    have := mixed_sum hβ h0 (Dm β L s y) (Dp β s) (Dp_sum hp h0 s) y
    rw [corr_Dp] at this
    refine Nat.le_trans this (Nat.le_of_eq ?_)
    congr 1
    exact sumN_congr fun x _ => by rw [ne01_symm β y x, Int.add_comm]
  have h3 := sumN_period L (fun y => (L * Dm β L s y - sg β y * corr β L s).natAbs) (fun y => by
    rw [sg_per hp]
    congr 3
    unfold Dm
    exact S_ext (fun i => by rw [show y + L + (L - (i + 1)) = y + (L - (i + 1)) + L by omega, sg_per hp]) s) (s + 1)
  have h4 : (sumN L fun x => 2 * (corr β L s).natAbs * ne01 β x (x + (s + 1))) ≤ (sumN L fun x => (L * Dp β s x - sg β x * corr β L s).natAbs) + sumN L fun x => (L * Dm β L s (x + (s + 1)) - sg β (x + (s + 1)) * corr β L s).natAbs := by
    rw [← sumN_add]
    refine sumN_le fun x _ => ?_
    rw [Dm_shift hp h0 hs]
    have a1 := sg_ne hβ x (x + (s + 1))
    rcases bit_cases (show ne01 β x (x + (s + 1)) ≤ 1 by unfold ne01; split <;> omega) with h | h
    · rw [h, Nat.mul_zero]; exact Nat.zero_le _
    · rw [h] at a1 ⊢
      rcases sg_cases β x with b | b <;> rcases sg_cases β (x + (s + 1)) with c | c <;> rw [b, c] at a1 ⊢ <;> omega
  rw [sumN_mul] at h4
  have h5 : 2 * (corr β L s).natAbs * dist β L (s + 1) = 2 * ((corr β L s).natAbs * dist β L (s + 1)) := Nat.mul_assoc _ _ _
  unfold dist at h5 ⊢
  omega
end
end BookCrossing.Beyond
