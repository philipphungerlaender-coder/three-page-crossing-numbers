import BookCrossing.Beyond.Signs
/-! The scale of an order of the vertices: the smallest distance at which many pairs of vertices are of different kinds. -/
namespace BookCrossing.Beyond
open BookCrossing.Every BookCrossing.Order

theorem ne01_le (β : Nat → Nat) (x y : Nat) : ne01 β x y ≤ 1 := by unfold ne01; split <;> omega
/-- absolute difference of two heights -/
def hd (β : Nat → Nat) (x y : Nat) : Nat := (ht β y - ht β x).natAbs
theorem hd_symm (β : Nat → Nat) (x y : Nat) : hd β x y = hd β y x := by unfold hd; omega

section
variable {β : Nat → Nat} (hβ : ∀ x, β x ≤ 1) {N : Nat} (hp : ∀ x, β (x + 2 * N) = β x) (hN : sumN (2 * N) β = N)
include hβ hN
theorem sg_zero : S (2 * N) (sg β) = 0 := by
  have h : S (2 * N) (sg β) = S (2 * N) fun x => 2 * ((β x : Nat) : Int) - 1 := S_ext (fun x => by
    have := hβ x
    unfold sg
    by_cases c : β x = 1
    · rw [ite_eq_left c, c]; rfl
    · rw [ite_eq_right c, show β x = 0 by omega]; rfl) _
  rw [h, S_sub, S_mul, S_cast, hN, S_const]; omega
/-- Every vertex has `N` vertices of the other kind. -/
theorem others (x : Nat) : (sumN (2 * N) fun y => ne01 β x y) = N := by
  have h1 : ∀ y, ne01 β x y = if β x = 1 then 1 - β y else β y := fun y => by
    have := hβ x; have := hβ y
    unfold ne01
    by_cases c : β x = 1
    · rw [ite_eq_left c]; split <;> omega
    · rw [ite_eq_right c]; split <;> omega
  rw [sumN_congr fun y _ => h1 y]
  by_cases c : β x = 1
  · rw [sumN_congr (G := fun y => 1 - β y) fun y _ => ite_eq_left c]
    have h2 : (sumN (2 * N) fun y => 1 - β y) + sumN (2 * N) β = 2 * N := by
      rw [← sumN_add, sumN_congr (G := fun _ => 1) fun y _ => by have := hβ y; omega, sumN_const, Nat.mul_one]
    omega
  · rw [sumN_congr (G := β) fun y _ => ite_eq_right c]; exact hN
theorem others' (x : Nat) : (sumN (2 * N) fun y => 1 - ne01 β x y) = N := by
  have h2 : (sumN (2 * N) fun y => 1 - ne01 β x y) + (sumN (2 * N) fun y => ne01 β x y) = 2 * N := by
    rw [← sumN_add, sumN_congr (G := fun _ => 1) fun y _ => by have := ne01_le β x y; omega, sumN_const, Nat.mul_one]
  have := others hβ hN x
  omega
include hp
/-- **The scale `s + 1`.** -/
theorem exists_scale (h0 : 0 < N) : ∃ s, s + 1 ≤ 2 * N ∧ N ≤ 2 * dist β (2 * N) (s + 1) ∧ ∀ i, i ≤ s → 2 * dist β (2 * N) i < N := by
  -- the mean value of all distances
  have h1 : (sumN (2 * N) fun e => dist β (2 * N) e) = 2 * N * N := by
    unfold dist
    rw [sumN_comm]
    refine Eq.trans (sumN_congr fun x _ => ?_) (sumN_const (2 * N) N)
    have := sumN_period (2 * N) (fun y => ne01 β x y) (fun y => by unfold ne01; rw [hp]) x
    rw [others hβ hN x] at this
    refine Eq.trans (sumN_congr fun e _ => ?_) this
    rw [Nat.add_comm]
  have h2 : ∃ e, e < 2 * N ∧ N ≤ 2 * dist β (2 * N) e := by
    apply Classical.byContradiction
    intro h
    have h3 : ∀ e, e < 2 * N → 2 * dist β (2 * N) e ≤ N := fun e he => by
      apply Nat.le_of_not_lt
      intro h4
      exact h ⟨e, he, Nat.le_of_lt h4⟩
    have h4 := sumN_le (n := 2 * N) h3
    rw [sumN_mul, h1, sumN_const] at h4
    have h5 : 0 < 2 * N * N := Nat.mul_pos (by omega) h0
    omega
  have h3 : ∀ e, N ≤ 2 * dist β (2 * N) e → ∃ s, s + 1 ≤ e ∧ N ≤ 2 * dist β (2 * N) (s + 1) ∧ ∀ i, i ≤ s → 2 * dist β (2 * N) i < N := by
    intro e
    induction e using Nat.strongRecOn with
    | ind e ih =>
      intro h
      rcases Nat.eq_zero_or_pos e with h4 | h4
      · subst h4; rw [dist_zero] at h; omega
      obtain ⟨s, rfl⟩ : ∃ s, e = s + 1 := ⟨e - 1, by omega⟩
      by_cases h5 : ∀ i, i ≤ s → 2 * dist β (2 * N) i < N
      · exact ⟨s, Nat.le_refl _, h, h5⟩
      · have h6 : ∃ i, i ≤ s ∧ N ≤ 2 * dist β (2 * N) i := by
          apply Classical.byContradiction
          intro h7
          refine h5 fun i hi => Nat.lt_of_not_le fun h8 => h7 ⟨i, hi, h8⟩
        obtain ⟨i, hi, h7⟩ := h6
        obtain ⟨s', h8, h9⟩ := ih i (by omega) h7
        exact ⟨s', by omega, h9⟩
  obtain ⟨e, he, h4⟩ := h2
  obtain ⟨s, h5, h6⟩ := h3 e h4
  exact ⟨s, by omega, h6⟩
/-- the signs at the ends of all pairs of vertices of different kinds -/
def Tot (β : Nat → Nat) (N s : Nat) : Nat := N2 (2 * N) fun x y => ne01 β x y * (Dp β s x + Dm β (2 * N) s y).natAbs
omit hp hβ hN in
theorem corr_large {s : Nat} (h : ∀ i, i ≤ s → 2 * dist β (2 * N) i < N) (hβ : ∀ x, β x ≤ 1) : s * N ≤ (corr β (2 * N) s).natAbs := by
  have h1 : 2 * (sumN s fun i => dist β (2 * N) (i + 1)) ≤ s * N := by
    rw [← sumN_mul]
    exact Nat.le_trans (sumN_le (G := fun _ => N) fun i hi => Nat.le_of_lt (h (i + 1) (by omega))) (Nat.le_of_eq (sumN_const s N))
  rw [corr_eq hβ]
  have h2 : (s : Int) * ((2 * N : Nat) : Int) = 2 * ((s * N : Nat) : Int) := by push_cast; grind
  omega
/-- **At the scale `s` the signs do not fit.** -/
theorem Tot_large {s : Nat} (hs : s ≤ 2 * N) (h1 : N ≤ 2 * dist β (2 * N) (s + 1)) (h : ∀ i, i ≤ s → 2 * dist β (2 * N) i < N) : s * (N * N) ≤ 4 * Tot β N s := by
  have h2 := signs_differ hβ hp (sg_zero hβ hN) hs
  have h3 := corr_large h hβ
  have h4 := Nat.mul_le_mul h3 h1
  have e1 : s * N * N = s * (N * N) := Nat.mul_assoc _ _ _
  have e2 : (corr β (2 * N) s).natAbs * (2 * dist β (2 * N) (s + 1)) = 2 * ((corr β (2 * N) s).natAbs * dist β (2 * N) (s + 1)) := by grind
  unfold Tot
  omega
omit hp in
/-- pairs of the same kind -/
theorem same_kind (h0 : 0 < N) : (N2 (2 * N) fun x y => (1 - ne01 β x y) * hd β x y) ≤ 2 * N2 (2 * N) fun x y => ne01 β x y * hd β x y := by
  have key : N * (N2 (2 * N) fun x y => (1 - ne01 β x y) * hd β x y) ≤ N * (2 * N2 (2 * N) fun x y => ne01 β x y * hd β x y) := by
    have a1 : N * (N2 (2 * N) fun x y => (1 - ne01 β x y) * hd β x y) = N2 (2 * N) fun x y => sumN (2 * N) fun z => (1 - ne01 β x y) * (ne01 β x z * hd β x y) := by
      rw [N2_mul_left]
      refine N2_congr fun x y _ _ => ?_
      rw [sumN_mul, sumN_mul_right, others hβ hN x]; grind
    have a2 : (N2 (2 * N) fun x y => sumN (2 * N) fun z => (1 - ne01 β x y) * (ne01 β x z * hd β x y)) ≤
        (N2 (2 * N) fun x y => sumN (2 * N) fun z => (1 - ne01 β x y) * (ne01 β x z * hd β x z)) + N2 (2 * N) fun x y => sumN (2 * N) fun z => (1 - ne01 β y x) * (ne01 β y z * hd β y z) := by
      rw [← N2_add]
      refine N2_le fun x y _ _ => ?_
      rw [← sumN_add]
      refine sumN_le fun z _ => ?_
      rw [ne01_symm β y x]
      by_cases c : β x = β y
      · have e1 : ne01 β y z = ne01 β x z := by unfold ne01; rw [c]
        rw [e1, ← Nat.mul_add, ← Nat.mul_add]
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
        unfold hd; omega
      · rw [show ne01 β x y = 1 from ite_eq_right c]; simp
    have a3 : (N2 (2 * N) fun x y => sumN (2 * N) fun z => (1 - ne01 β x y) * (ne01 β x z * hd β x z)) = N * N2 (2 * N) fun x z => ne01 β x z * hd β x z := by
      unfold N2
      rw [← sumN_mul]
      refine sumN_congr fun x _ => ?_
      rw [sumN_congr fun y _ => sumN_mul (2 * N) (1 - ne01 β x y) fun z => ne01 β x z * hd β x z, sumN_mul_right, others' hβ hN x]
    have a4 : (N2 (2 * N) fun x y => sumN (2 * N) fun z => (1 - ne01 β y x) * (ne01 β y z * hd β y z)) = N * N2 (2 * N) fun x z => ne01 β x z * hd β x z := by
      rw [N2_comm]; exact a3
    rw [a1]
    refine Nat.le_trans a2 (Nat.le_of_eq ?_)
    rw [a3, a4]; grind
  exact Nat.le_of_mul_le_mul_left key h0
/-- **The heights differ at the scale `s`.** -/
theorem heights_differ (h0 : 0 < N) {s : Nat} (hs : s ≤ 2 * N) : Tot β N s ≤ 4 * (N2 (2 * N) fun x y => ne01 β x y * hd β x y) + 2 * (N * N) := by
  have hz := sg_zero hβ hN
  have a1 : Tot β N s ≤ (N2 (2 * N) fun x y => ne01 β x y * hd β x y) + (N2 (2 * N) fun x y => ne01 β x y) + N2 (2 * N) fun x y => hd β (x + (s + 1)) (y + (2 * N - s)) := by
    unfold Tot
    rw [← N2_add, ← N2_add]
    refine N2_le fun x y _ _ => ?_
    rcases bit_cases (ne01_le β x y) with h | h
    · rw [h]; simp
    · rw [h, Nat.one_mul, Nat.one_mul, Dp_ht, Dm_ht hs, ht_per hp hz]
      have h2 : ht β (x + 1) = ht β x + sg β x := rfl
      have h3 := sg_cases β x
      unfold hd
      rw [show x + (s + 1) = x + 1 + s by omega]
      omega
  have a2 : (N2 (2 * N) fun x y => hd β (x + (s + 1)) (y + (2 * N - s))) = N2 (2 * N) (hd β) := by
    have b1 : ∀ x, (sumN (2 * N) fun y => hd β x (y + (2 * N - s))) = sumN (2 * N) fun y => hd β x y := fun x =>
      sumN_period (2 * N) (fun y => hd β x y) (fun y => by unfold hd; rw [ht_per hp hz]) _
    unfold N2
    rw [sumN_congr fun x _ => b1 (x + (s + 1))]
    exact sumN_period (2 * N) (fun x => sumN (2 * N) fun y => hd β x y) (fun x => sumN_congr fun y _ => by unfold hd; rw [ht_per hp hz]) _
  have a3 : N2 (2 * N) (hd β) = (N2 (2 * N) fun x y => ne01 β x y * hd β x y) + N2 (2 * N) fun x y => (1 - ne01 β x y) * hd β x y := by
    rw [← N2_add]
    refine N2_congr fun x y _ _ => ?_
    rcases bit_cases (ne01_le β x y) with h | h <;> rw [h] <;> simp
  have a4 := same_kind hβ hN h0
  have a5 : (N2 (2 * N) fun x y => ne01 β x y) = 2 * (N * N) := by
    unfold N2
    rw [sumN_congr fun x _ => others hβ hN x, sumN_const, Nat.mul_assoc]
  omega
end

/-! ## Small distances -/
section
variable {β : Nat → Nat} {L : Nat} (hp : ∀ x, β (x + L) = β x)
include hp
theorem dist_sub (a i : Nat) : dist β L a ≤ dist β L (a + i) + dist β L i := by
  have h := sumN_period L (fun x => ne01 β x (x + i)) (fun x => by unfold ne01; rw [hp, show x + L + i = x + i + L by omega, hp]) a
  unfold dist
  rw [← h, ← sumN_add]
  refine sumN_le fun x _ => ?_
  rw [show x + a + i = x + (a + i) by omega]
  unfold ne01
  by_cases h1 : β x = β (x + a)
  · rw [ite_eq_left h1]; exact Nat.zero_le _
  · rw [ite_eq_right h1]; split <;> split <;> omega
/-- If there are many pairs of different kinds at some distance, then there are many of them at small distances. -/
theorem dist_chain (h E : Nat) : h * dist β L E ≤ 2 * (E / h + 1) * sumN (2 * h) fun i => dist β L (i + 1) := by
  rcases Nat.eq_zero_or_pos h with h0 | h0
  · subst h0; rw [Nat.zero_mul]; exact Nat.zero_le _
  have small : ∀ a, a ≤ h → h * dist β L a ≤ 2 * sumN (2 * h) fun i => dist β L (i + 1) := by
    intro a ha
    have h1 : h * dist β L a ≤ (sumN h fun i => dist β L (a + i + 1)) + sumN h fun i => dist β L (i + 1) := by
      rw [← sumN_const, ← sumN_add]
      exact sumN_le fun i _ => dist_sub hp a (i + 1)
    have h2 := sumN_split (fun i => dist β L (i + 1)) a h
    have h3 := sumN_mono_len (fun i => dist β L (i + 1)) (show a + h ≤ 2 * h by omega)
    have h4 := sumN_mono_len (fun i => dist β L (i + 1)) (show h ≤ 2 * h by omega)
    omega
  have many : ∀ q r, dist β L (q * h + r) ≤ q * dist β L h + dist β L r := by
    intro q r
    induction q with
    | zero => rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.zero_add]; exact Nat.le_refl _
    | succ q ih =>
      have := dist_add β L hp h (q * h + r)
      rw [show (q + 1) * h + r = h + (q * h + r) by grind, Nat.succ_mul]
      omega
  have h1 := many (E / h) (E % h)
  rw [show E / h * h + E % h = E by rw [Nat.mul_comm]; exact Nat.div_add_mod E h] at h1
  have h2 := Nat.mul_le_mul_left h h1
  have h3 := small h (Nat.le_refl _)
  have h4 := small (E % h) (Nat.le_of_lt (Nat.mod_lt _ h0))
  have h5 := Nat.mul_le_mul_left (E / h) h3
  rw [Nat.mul_add] at h2
  have e1 : h * (E / h * dist β L h) = E / h * (h * dist β L h) := by grind
  have e2 : 2 * (E / h + 1) * (sumN (2 * h) fun i => dist β L (i + 1)) = E / h * (2 * sumN (2 * h) fun i => dist β L (i + 1)) + 2 * sumN (2 * h) fun i => dist β L (i + 1) := by grind
  omega
end
end BookCrossing.Beyond
