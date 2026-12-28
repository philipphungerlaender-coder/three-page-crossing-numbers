import BookCrossing.Beyond.Deficits
/-! **Case 3:** the scale of the order is a fixed part of the circle. Then most edges have different numbers of vertices of the two kinds on each side, so many vertices have too few edges. -/
namespace BookCrossing.Beyond
open BookCrossing.Every BookCrossing.Order

section
variable {β : Nat → Nat} {cl : Nat → Nat → Nat} {k N : Nat} (hK : Config β cl k N)
include hK
/-- the deviations of the numbers of edges on all pages -/
theorem dev_pages {ρ : Nat} (hN : N = k * ρ) : (sumN k fun c => dev (2 * N) ρ (page cl N c)) = 2 * missing (2 * N) k ρ (page cl N) := by
  have h := missing_surplus (2 * N) k ρ (page cl N)
  rw [pages_all hK, show k * (2 * N * ρ) = 2 * (N * N) by rw [show N * N = k * ρ * N by rw [← hN]]; grind] at h
  have h1 : (sumN k fun c => dev (2 * N) ρ (page cl N c)) = surplus (2 * N) k ρ (page cl N) + missing (2 * N) k ρ (page cl N) := by
    unfold dev surplus missing
    rw [← sumN_add]
    refine sumN_congr fun c _ => ?_
    rw [← sumN_add]
    rfl
  omega
omit hK in
theorem missing_kept (S P ρ : Nat) : missing (2 * N) k ρ (page cl N) ≤ missing (2 * N) k ρ (kept cl N S P) := by
  refine sumN_le fun c _ => sumN_le fun z _ => ?_
  have : degree (2 * N) (kept cl N S P c) z ≤ degree (2 * N) (page cl N c) z := sumN_le fun y _ => clean_le z y
  omega
omit hK in
/-- the heights of all pairs of vertices of different kinds -/
theorem heights_half (β : Nat → Nat) : (N2 (2 * N) fun x y => ne01 β x y * hd β x y) ≤ 2 * (N2 (2 * N) fun x y => if x < y then ne01 β x y * (height (2 * N) (sg β) x y).natAbs else 0) + 2 * N2 (2 * N) (ne01 β) := by
  have h1 : (N2 (2 * N) fun x y => ne01 β x y * hd β x y) = (N2 (2 * N) fun x y => if x < y then ne01 β x y * hd β x y else 0) + N2 (2 * N) fun x y => if y < x then ne01 β y x * hd β y x else 0 := by
    rw [← N2_add]
    refine N2_congr fun x y _ _ => ?_
    rcases Nat.lt_trichotomy x y with h | h | h
    · rw [ite_eq_left h, ite_eq_right (by omega)]; rfl
    · subst h; rw [ne01_self]; simp
    · rw [ite_eq_right (by omega), ite_eq_left h, ne01_symm β x y, hd_symm β x y, Nat.zero_add]
  have h2 : (N2 (2 * N) fun x y => if y < x then ne01 β y x * hd β y x else 0) = N2 (2 * N) fun x y => if x < y then ne01 β x y * hd β x y else 0 := N2_comm _ _
  have h3 : (N2 (2 * N) fun x y => if x < y then ne01 β x y * hd β x y else 0) ≤ (N2 (2 * N) fun x y => if x < y then ne01 β x y * (height (2 * N) (sg β) x y).natAbs else 0) + N2 (2 * N) (ne01 β) := by
    rw [← N2_add]
    refine N2_le fun x y _ hy => ?_
    by_cases c : x < y
    · rw [ite_eq_left c, ite_eq_left c, height_eq c (Nat.le_of_lt hy)]
      have a1 : hd β x y ≤ (ht β y - ht β (x + 1)).natAbs + 1 := by
        have h2 : ht β (x + 1) = ht β x + sg β x := rfl
        have h3 := sg_cases β x
        unfold hd; omega
      have := Nat.mul_le_mul_left (ne01 β x y) a1
      rw [Nat.mul_add, Nat.mul_one] at this
      exact this
    · rw [ite_eq_right c]; exact Nat.zero_le _
  omega
theorem tall {Λ₄ ρ s : Nat} (hN : N = k * ρ) (hN0 : 0 < N) (hs : s ≤ 2 * N) (h1 : N ≤ 2 * dist β (2 * N) (s + 1)) (h2 : ∀ i, i ≤ s → 2 * dist β (2 * N) i < N) (h3 : N ≤ Λ₄ * s) (h4 : 512 * Λ₄ ≤ k) (h5 : 2048 * Λ₄ ≤ ρ)
    (hcr : TG cl k (2 * N) ≤ ρ * ρ * (N * N)) : N * N ≤ 256 * Λ₄ * missing (2 * N) k ρ (page cl N) := by
  have hρ : 0 < ρ := by
    rcases Nat.eq_zero_or_pos ρ with h | h
    · subst h; omega
    · exact h
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; omega
    · exact h
  have a1 := Tot_large hK.le hK.per hK.cnt hs h1 h2
  have a2 := heights_differ hK.le hK.per hK.cnt hN0 hs
  have a3 := heights_half (N := N) β
  have a4 : N2 (2 * N) (ne01 β) = 2 * (N * N) := by
    unfold N2
    rw [sumN_congr fun x _ => others hK.le hK.cnt x, sumN_const, Nat.mul_assoc]
  -- the heights on all pages
  have a5 := sumN_le (n := k) fun c hc => page_heights (page_page hK c) (ρ := ρ) (sg_cases β) fun x y h => sg_add hK.le (page_kinds hK hc h)
  have a6 : (sumN k fun c => N2 (2 * N) fun x y => if x < y then page cl N c x y * (height (2 * N) (sg β) x y).natAbs else 0) = N2 (2 * N) fun x y => if x < y then ne01 β x y * (height (2 * N) (sg β) x y).natAbs else 0 := by
    have h := pages_weight hK fun x y => if x < y then (height (2 * N) (sg β) x y).natAbs else 0
    refine Eq.trans (sumN_congr fun c _ => N2_congr fun x y _ _ => ?_) (h.trans (N2_congr fun x y _ _ => ?_)) <;> split <;> simp
  rw [sumN_mul, a6, sumN_add, sumN_add, sumN_mul, sumN_mul, sumN_mul, sumN_mul, dev_pages hK hN, pages_crossings, pages_all hK] at a5
  generalize (N2 (2 * N) fun x y => if x < y then ne01 β x y * (height (2 * N) (sg β) x y).natAbs else 0) = H at *
  generalize missing (2 * N) k ρ (page cl N) = M at *
  generalize TG cl k (2 * N) = X at *
  have b1 : s * (N * N) ≤ 32 * H + 72 * (N * N) := by omega
  have b2 := Nat.mul_le_mul_left ρ b1
  have b3 : ρ * (s * (N * N)) ≤ 128 * (ρ * N * M) + 64 * (ρ * ρ * (N * N)) + 256 * (N * (N * N)) + 72 * (ρ * (N * N)) := by
    have e1 : ρ * (32 * H + 72 * (N * N)) = 32 * (ρ * H) + 72 * (ρ * (N * N)) := by grind
    have e2 : ρ * (2 * N) * (2 * M) = 4 * (ρ * N * M) := by grind
    have e3 : 2 * (2 * N * (2 * (N * N))) = 8 * (N * (N * N)) := by grind
    rw [e1] at b2
    rw [e2, e3] at a5
    omega
  -- we divide by `ρ * N`
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hρ hN0)
  have c1 := Nat.mul_le_mul_right (ρ * (N * N)) h3
  have c2 := Nat.mul_le_mul_left Λ₄ b3
  have c3 := Nat.mul_le_mul_right (ρ * ρ * (N * N)) h4
  have c4 := Nat.mul_le_mul_right (N * (N * N)) h5
  have c5 : 2048 * Λ₄ * (ρ * (N * N)) ≤ N * (ρ * (N * N)) := by
    refine Nat.mul_le_mul_right _ (Nat.le_trans h5 ?_)
    rw [hN]; exact Nat.le_mul_of_pos_left ρ hk
  have e1 : Λ₄ * s * (ρ * (N * N)) = Λ₄ * (ρ * (s * (N * N))) := by grind
  have e2 : k * (ρ * ρ * (N * N)) = N * (ρ * (N * N)) := by
    rw [show k * (ρ * ρ * (N * N)) = k * ρ * (ρ * (N * N)) by grind, ← hN]
  have e3 : ρ * (N * (N * N)) = N * (ρ * (N * N)) := by grind
  have e4 : ρ * N * (N * N) = N * (ρ * (N * N)) := by grind
  have e5 : Λ₄ * (128 * (ρ * N * M) + 64 * (ρ * ρ * (N * N)) + 256 * (N * (N * N)) + 72 * (ρ * (N * N))) = 128 * (Λ₄ * (ρ * N * M)) + 64 * (Λ₄ * (ρ * ρ * (N * N))) + 256 * (Λ₄ * (N * (N * N))) + 72 * (Λ₄ * (ρ * (N * N))) := by grind
  have e6 : ρ * N * (256 * Λ₄ * M) = 256 * (Λ₄ * (ρ * N * M)) := by grind
  have e7 : 512 * Λ₄ * (ρ * ρ * (N * N)) = 512 * (Λ₄ * (ρ * ρ * (N * N))) := Nat.mul_assoc _ _ _
  have e8 : 2048 * Λ₄ * (N * (N * N)) = 2048 * (Λ₄ * (N * (N * N))) := Nat.mul_assoc _ _ _
  have e9 : 2048 * Λ₄ * (ρ * (N * N)) = 2048 * (Λ₄ * (ρ * (N * N))) := Nat.mul_assoc _ _ _
  rw [e1] at c1
  rw [e5] at c2
  rw [e7, e2] at c3
  rw [e8, e3] at c4
  rw [e9] at c5
  rw [e4, e6]
  omega
end
end BookCrossing.Beyond
