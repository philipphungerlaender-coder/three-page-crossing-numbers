import BookCrossing.K7.Lower
import BookCrossing.K7.Upper
import BookCrossing.Limit
/-!
# The 3-page crossing number of `K_{7,n}`

Main results: `lower_bound`, `upper_bound`, `crossing_number_K7n` and `limit_K7n`.
-/
namespace BookCrossing.K7
open BookCrossing

/-- The 3-page crossing number `c` of `K_{7,n}` satisfies `1581 n² - 20622 n ≤ 1964 c ≤ 1581 (n + 981)²`. -/
theorem crossing_number_K7n (n c : Nat) (h : IsBookCrossingNumber 7 n 3 c) : 1581 * (n * n) ≤ 1964 * c + 20622 * n ∧ 1964 * c ≤ 1581 * ((n + 981) * (n + 981)) := by
  obtain ⟨⟨D, hD⟩, hmin⟩ := h
  refine ⟨?_, ?_⟩
  · rw [← hD]; exact lower_bound n D
  · exact Nat.le_trans (Nat.mul_le_mul_left 1964 (hmin (plan.drawing n))) (upper_bound n)

/-- The crossing number exists. -/
theorem exists_crossing_number (n : Nat) : ∃ c, IsBookCrossingNumber 7 n 3 c := exists_crossingNumber (plan.drawing n)

/-- Asymptotically the 3-page crossing number of `K_{7,n}` is `1581 n² / 1964`: for every `ε > 0` the quotient `c / n²` differs from `1581 / 1964` by less than `ε` for all large `n`. -/
theorem limit_K7n (ε : Rat) (hε : 0 < ε) : ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ c : Nat, IsBookCrossingNumber 7 n 3 c →
    1581 / 1964 - ε < (c : Rat) / ((n : Rat) * n) ∧ (c : Rat) / ((n : Rat) * n) < 1581 / 1964 + ε := by
  refine ⟨(1581 * (2 * 981 + 981 * 981) + 1 + (20622 + 1)) * ε.den, fun n hn c h => ?_⟩
  obtain ⟨h1, h2⟩ := crossing_number_K7n n c h
  exact ⟨lower_arith 1581 1964 20622 (by decide) ε hε n c (Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) hn) h1,
    upper_arith 1581 1964 981 (by decide) ε hε n c (Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) hn) h2⟩
end BookCrossing.K7
