import BookCrossing.K8.Lower
import BookCrossing.Flag.Upper
import BookCrossing.Limit
/-!
# The 3-page crossing number of `K_{8,n}`

Main results: `lower_bound`, `crossing_number_K8n` and `limit_K8n`. The upper bound is the general one of `Flag/Upper.lean`.
-/
namespace BookCrossing.K8
open BookCrossing

/-- The 3-page crossing number `c` of `K_{8,n}` satisfies `(7 n² - 84 n) / 6 ≤ c ≤ 7 ⌊(n - 1) (n - 2) / 6⌋`. -/
theorem crossing_number_K8n (n c : Nat) (h : IsBookCrossingNumber 8 n 3 c) : 7 * (n * n) ≤ 6 * c + 84 * n ∧ c ≤ 7 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨⟨D, hD⟩, hmin⟩ := h
  refine ⟨?_, ?_⟩
  · rw [← hD]; exact lower_bound n D
  · exact Nat.le_trans (hmin (Flag.drawing 8 n)) (Flag.drawing_crossings 8 n)

/-- The crossing number exists. -/
theorem exists_crossing_number (n : Nat) : ∃ c, IsBookCrossingNumber 8 n 3 c := exists_crossingNumber (Flag.drawing 8 n)

/-- Asymptotically the 3-page crossing number of `K_{8,n}` is `7 n² / 6`: for every `ε > 0` the quotient `c / n²` differs from `7 / 6` by less than `ε` for all large `n`. -/
theorem limit_K8n (ε : Rat) (hε : 0 < ε) : ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ c : Nat, IsBookCrossingNumber 8 n 3 c →
    7 / 6 - ε < (c : Rat) / ((n : Rat) * n) ∧ (c : Rat) / ((n : Rat) * n) < 7 / 6 + ε := by
  refine ⟨(84 + 1) * ε.den, fun n hn c h => ?_⟩
  obtain ⟨h1, h2⟩ := crossing_number_K8n n c h
  have h3 : 6 * c ≤ 7 * (n * n) := by
    have h4 : 6 * ((n - 1) * (n - 2) / 6) ≤ n * n := Nat.le_trans (Nat.mul_div_le _ 6) (Nat.mul_le_mul (Nat.sub_le n 1) (Nat.sub_le n 2))
    omega
  exact ⟨lower_arith 7 6 84 (by decide) ε hε n c hn (by omega),
    upper_arith 7 6 0 (by decide) ε hε n c (Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) hn) (by simpa using h3)⟩
end BookCrossing.K8
