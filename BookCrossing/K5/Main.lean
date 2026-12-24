import BookCrossing.K5.Lower
import BookCrossing.K5.Upper
import BookCrossing.Limit
/-!
# The 3-page crossing number of `K_{5,n}`

Main results: `lower_bound`, `upper_bound`, `crossing_number_K5n` and `limit_K5n`.
-/
namespace BookCrossing.K5
open BookCrossing

/-- The 3-page crossing number `c` of `K_{5,n}` satisfies `71 n² - 1140 n ≤ 228 c ≤ 71 (n + 113)²`. -/
theorem crossing_number_K5n (n c : Nat) (h : IsBookCrossingNumber 5 n 3 c) : 71 * (n * n) ≤ 228 * c + 1140 * n ∧ 228 * c ≤ 71 * ((n + 113) * (n + 113)) := by
  obtain ⟨⟨D, hD⟩, hmin⟩ := h
  refine ⟨?_, ?_⟩
  · rw [← hD]; exact lower_bound n D
  · exact Nat.le_trans (Nat.mul_le_mul_left 228 (hmin (plan.drawing n))) (upper_bound n)

/-- The crossing number exists. -/
theorem exists_crossing_number (n : Nat) : ∃ c, IsBookCrossingNumber 5 n 3 c := exists_crossingNumber (plan.drawing n)

/-- Asymptotically the 3-page crossing number of `K_{5,n}` is `71 n² / 228`: for every `ε > 0` the quotient `c / n²` differs from `71 / 228` by less than `ε` for all large `n`. -/
theorem limit_K5n (ε : Rat) (hε : 0 < ε) : ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ c : Nat, IsBookCrossingNumber 5 n 3 c →
    71 / 228 - ε < (c : Rat) / ((n : Rat) * n) ∧ (c : Rat) / ((n : Rat) * n) < 71 / 228 + ε := by
  refine ⟨(71 * (2 * 113 + 113 * 113) + 1 + (1140 + 1)) * ε.den, fun n hn c h => ?_⟩
  obtain ⟨h1, h2⟩ := crossing_number_K5n n c h
  exact ⟨lower_arith 71 228 1140 (by decide) ε hε n c (Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) hn) h1,
    upper_arith 71 228 113 (by decide) ε hε n c (Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) hn) h2⟩
end BookCrossing.K5
