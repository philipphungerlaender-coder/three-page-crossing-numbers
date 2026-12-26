import BookCrossing.K6.Exact.Corollaries
/-!
# The 3-page crossing number of `K_{6,n}`

Main results: `crossing_number_K6n_exact` (in `BookCrossing.K6.Exact.Main`), `crossing_number_K6n` (bounds for all `n`) and `limit_K6n`.
-/
namespace BookCrossing.K6
open BookCrossing

/-- The 3-page crossing number `c` of `K_{6,n}` satisfies `(n² - 3 n - 4) / 2 ≤ c ≤ 3 ⌊(n - 1) (n - 2) / 6⌋`. -/
theorem crossing_number_K6n (n c : Nat) (h : IsBookCrossingNumber 6 n 3 c) : n * n ≤ 2 * c + 3 * n + 4 ∧ c ≤ 3 * ((n - 1) * (n - 2) / 6) := Exact.bounds n c h

/-- For `n ≥ 18` the 3-page crossing number of `K_{6,n}` is `3 ⌊(n - 1) (n - 2) / 6⌋`. -/
theorem crossing_number_K6n_large (n c : Nat) (hn : 18 ≤ n) (h : IsBookCrossingNumber 6 n 3 c) : c = 3 * ((n - 1) * (n - 2) / 6) := Exact.crossing_number_from_18 n c hn h

/-- The crossing number exists. -/
theorem exists_crossing_number (n : Nat) : ∃ c, IsBookCrossingNumber 6 n 3 c := exists_crossingNumber (Flag.drawing 6 n)

/-- Asymptotically the 3-page crossing number of `K_{6,n}` is `n² / 2`: for every `ε > 0` the quotient `c / n²` differs from `1 / 2` by less than `ε` for all large `n`. -/
theorem limit_K6n (ε : Rat) (hε : 0 < ε) : ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ c : Nat, IsBookCrossingNumber 6 n 3 c →
    1 / 2 - ε < (c : Rat) / ((n : Rat) * n) ∧ (c : Rat) / ((n : Rat) * n) < 1 / 2 + ε := by
  refine ⟨(7 + 1) * ε.den, fun n hn c h => ?_⟩
  obtain ⟨h1, h2⟩ := crossing_number_K6n n c h
  have hd := ε.den_pos
  have h3 : 2 * c ≤ n * n := by
    rcases Nat.lt_or_ge n 2 with h4 | h4
    · omega
    · have := Exact.square n h4; omega
  exact ⟨lower_arith 1 2 7 (by decide) ε hε n c hn (by omega),
    upper_arith 1 2 0 (by decide) ε hε n c (Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) hn) (by simpa using h3)⟩
end BookCrossing.K6
