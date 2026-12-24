import BookCrossing.K6.Lower
import BookCrossing.K6.Upper
import BookCrossing.Limit
/-!
# The 3-page crossing number of `K_{6,n}`

Main results: `lower_bound`, `upper_bound`, `crossing_number_K6n` and `limit_K6n`.
-/
namespace BookCrossing.K6
open BookCrossing

/-- The 3-page crossing number `c` of `K_{6,n}` satisfies `n² - 15 n ≤ 2 c ≤ n²`. -/
theorem crossing_number_K6n (n c : Nat) (h : IsBookCrossingNumber 6 n 3 c) : n * n ≤ 2 * c + 15 * n ∧ 2 * c ≤ n * n := by
  obtain ⟨⟨D, hD⟩, hmin⟩ := h
  refine ⟨?_, ?_⟩
  · rw [← hD]; exact lower_bound n D
  · exact Nat.le_trans (Nat.mul_le_mul_left 2 (hmin (plan.drawing n))) (upper_bound n)

/-- The crossing number exists. -/
theorem exists_crossing_number (n : Nat) : ∃ c, IsBookCrossingNumber 6 n 3 c := exists_crossingNumber (plan.drawing n)

/-- Asymptotically the 3-page crossing number of `K_{6,n}` is `n² / 2`: for every `ε > 0` the quotient `c / n²` differs from `1 / 2` by less than `ε` for all large `n`. -/
theorem limit_K6n (ε : Rat) (hε : 0 < ε) : ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ c : Nat, IsBookCrossingNumber 6 n 3 c →
    1 / 2 - ε < (c : Rat) / ((n : Rat) * n) ∧ (c : Rat) / ((n : Rat) * n) < 1 / 2 + ε := by
  refine ⟨(15 + 1) * ε.den, fun n hn c h => ?_⟩
  obtain ⟨h1, h2⟩ := crossing_number_K6n n c h
  exact ⟨lower_arith 1 2 15 (by decide) ε hε n c hn (by omega),
    upper_arith 1 2 0 (by decide) ε hε n c (Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) hn) (by simpa using h2)⟩
end BookCrossing.K6
