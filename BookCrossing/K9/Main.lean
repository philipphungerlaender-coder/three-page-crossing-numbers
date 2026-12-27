import BookCrossing.K9.Lower
import BookCrossing.K6.Main
import BookCrossing.Flag.Upper
import BookCrossing.Limit
/-!
# The 3-page crossing number of `K_{9,n}`

Main results: `crossing_number_K9n_exact` (the exact value for `n ≥ 15`), `crossing_number_K9n` (bounds for all `n`) and `limit_K9n`.
The lower bounds are proved in `Lower.lean`, the drawings are in `Flag/Upper.lean`.
-/
namespace BookCrossing.K9
open BookCrossing BookCrossing.Check BookCrossing.Cyclic

/-- Every 3-page drawing of `K_{9,n}` has at least `(3 n² - 9 n - 14) / 2` crossings. -/
theorem lower (n : Nat) (D : BookDrawing 9 n 3) : 3 * (n * n) ≤ 2 * crossings D + 9 * n + 14 := by
  obtain ⟨T, h1, h2⟩ := exists_types_pairs (by decide) n D
  have h3 := bound_all T
  rw [h1] at h3
  have h4 : ((3 * (n * n) : Nat) : Int) ≤ ((2 * crossings D + 9 * n + 15 : Nat) : Int) := by simp only [Int.natCast_add, Int.natCast_mul]; omega
  have h5 := Int.ofNat_le.mp h4
  have h6 := K6.Exact.square_mod n
  omega
/-- For `n ≥ 15` every 3-page drawing of `K_{9,n}` has at least `9 ⌊(n - 1) (n - 2) / 6⌋` crossings. -/
theorem lower_large (n : Nat) (hn : 15 ≤ n) (D : BookDrawing 9 n 3) : 9 * ((n - 1) * (n - 2) / 6) ≤ crossings D := by
  obtain ⟨T, h1, h2⟩ := exists_types_pairs (by decide) n D
  have h3 := bound T (by omega)
  rw [h1] at h3
  have h4 : ((3 * (n * n) + (if n % 3 = 0 then 0 else 6) : Nat) : Int) ≤ ((2 * crossings D + 9 * n + 1 : Nat) : Int) := by
    generalize (if n % 3 = 0 then 0 else 6 : Nat) = r at *
    simp only [Int.natCast_add, Int.natCast_mul]; omega
  have h5 := Int.ofNat_le.mp h4
  have h6 := K6.Exact.square_mod n
  have h7 := K6.Exact.square n (by omega)
  split at h5
  · next h3 =>
    obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    have h8 := K6.Exact.square_mod k
    have e : 3 * k * (3 * k) = 9 * (k * k) := by grind
    rw [e] at h5 h7
    omega
  · omega

/-- The 3-page crossing number `c` of `K_{9,n}` satisfies `(3 n² - 9 n - 14) / 2 ≤ c ≤ 9 ⌊(n - 1) (n - 2) / 6⌋`. -/
theorem crossing_number_K9n (n c : Nat) (h : IsBookCrossingNumber 9 n 3 c) : 3 * (n * n) ≤ 2 * c + 9 * n + 14 ∧ c ≤ 9 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨⟨D, hD⟩, hmin⟩ := h
  constructor
  · rw [← hD]; exact lower n D
  · exact Nat.le_trans (hmin (Flag.drawing 9 n)) (Flag.drawing_crossings 9 n)

/-- For `n ≥ 15` the 3-page crossing number of `K_{9,n}` is `9 ⌊(n - 1) (n - 2) / 6⌋`. -/
theorem crossing_number_K9n_exact (n c : Nat) (hn : 15 ≤ n) (h : IsBookCrossingNumber 9 n 3 c) : c = 9 * ((n - 1) * (n - 2) / 6) := by
  apply Nat.le_antisymm (crossing_number_K9n n c h).2
  obtain ⟨⟨D, hD⟩, -⟩ := h
  rw [← hD]; exact lower_large n hn D

/-- The crossing number exists. -/
theorem exists_crossing_number (n : Nat) : ∃ c, IsBookCrossingNumber 9 n 3 c := exists_crossingNumber (Flag.drawing 9 n)

/-- Asymptotically the 3-page crossing number of `K_{9,n}` is `3 n² / 2`: for every `ε > 0` the quotient `c / n²` differs from `3 / 2` by less than `ε` for all large `n`. -/
theorem limit_K9n (ε : Rat) (hε : 0 < ε) : ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ c : Nat, IsBookCrossingNumber 9 n 3 c →
    3 / 2 - ε < (c : Rat) / ((n : Rat) * n) ∧ (c : Rat) / ((n : Rat) * n) < 3 / 2 + ε := by
  refine ⟨(27 + 1) * ε.den, fun n hn c h => ?_⟩
  obtain ⟨h1, h2⟩ := crossing_number_K9n n c h
  have hd := ε.den_pos
  have h3 : 2 * c ≤ 3 * (n * n) := by
    rcases Nat.lt_or_ge n 2 with h4 | h4
    · omega
    · have := K6.Exact.square n h4; omega
  exact ⟨lower_arith 3 2 27 (by decide) ε hε n c hn (by omega),
    upper_arith 3 2 0 (by decide) ε hε n c (Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) hn) (by simpa using h3)⟩
end BookCrossing.K9
