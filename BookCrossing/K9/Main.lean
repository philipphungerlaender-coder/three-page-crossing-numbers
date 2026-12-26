import BookCrossing.K9.Lower
import BookCrossing.Flag.Upper
import BookCrossing.Limit
/-!
# The 3-page crossing number of `K_{9,n}`

Main results: `lower_bound`, `crossing_number_K9n` and `limit_K9n`. The upper bound is the general one of `Flag/Upper.lean`.
-/
namespace BookCrossing.K9
open BookCrossing

/-- The 3-page crossing number `c` of `K_{9,n}` satisfies `(3 n² - 36 n) / 2 ≤ c ≤ 9 ⌊(n - 1) (n - 2) / 6⌋`. -/
theorem crossing_number_K9n (n c : Nat) (h : IsBookCrossingNumber 9 n 3 c) : 3 * (n * n) ≤ 2 * c + 36 * n ∧ c ≤ 9 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨⟨D, hD⟩, hmin⟩ := h
  refine ⟨?_, ?_⟩
  · rw [← hD]; exact lower_bound n D
  · exact Nat.le_trans (hmin (Flag.drawing 9 n)) (Flag.drawing_crossings 9 n)

/-- The crossing number exists. -/
theorem exists_crossing_number (n : Nat) : ∃ c, IsBookCrossingNumber 9 n 3 c := exists_crossingNumber (Flag.drawing 9 n)

/-- Asymptotically the 3-page crossing number of `K_{9,n}` is `3 n² / 2`: for every `ε > 0` the quotient `c / n²` differs from `3 / 2` by less than `ε` for all large `n`. -/
theorem limit_K9n (ε : Rat) (hε : 0 < ε) : ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ c : Nat, IsBookCrossingNumber 9 n 3 c →
    3 / 2 - ε < (c : Rat) / ((n : Rat) * n) ∧ (c : Rat) / ((n : Rat) * n) < 3 / 2 + ε := by
  refine ⟨(36 + 1) * ε.den, fun n hn c h => ?_⟩
  obtain ⟨h1, h2⟩ := crossing_number_K9n n c h
  have h3 : 2 * c ≤ 3 * (n * n) := by
    have h4 : 6 * ((n - 1) * (n - 2) / 6) ≤ n * n := Nat.le_trans (Nat.mul_div_le _ 6) (Nat.mul_le_mul (Nat.sub_le n 1) (Nat.sub_le n 2))
    omega
  exact ⟨lower_arith 3 2 36 (by decide) ε hε n c hn (by omega),
    upper_arith 3 2 0 (by decide) ε hε n c (Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) hn) (by simpa using h3)⟩
end BookCrossing.K9
