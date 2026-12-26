import BookCrossing.K9.Facts
import BookCrossing.K9.Pairs
import BookCrossing.K9.Rows1
import BookCrossing.K9.Rows2
import BookCrossing.K9.List1
import BookCrossing.K9.List2
import BookCrossing.K6.Main
/-!
# The 3-page crossing number of `K_{9,n}`

Main results: `crossing_number_K9n` (bounds for all `n` with a constant difference), `crossing_number_K9n_large` (exact value if `n ≥ 1203` is divisible by 3) and `limit_K9n`.
-/
namespace BookCrossing.K9
open BookCrossing BookCrossing.Check BookCrossing.Cyclic

theorem good : C9.Good h K al 3 9 S a1 a2 L1 L2 where
  small := by decide
  ok := ok
  geo := geo
  kT := rfl
  lam := by decide +kernel
  cap := fun d hd => cap d (Nat.lt_succ_of_le hd)
  pairs := pairs
  diag := diag
  first := first
  ok1 := ok1
  ok2 := ok2
  near1 := near1
  near2 := near2
  self1 := self1
  self2 := self2

theorem lower (n : Nat) (D : BookDrawing 9 n 3) :
    3 * (n * n) ≤ 2 * crossings D + 9 * n + 19 ∧ (1203 ≤ n → 3 * (n * n) + 1 ≤ 2 * crossings D + 9 * n ∨ (3 * (n * n) ≤ 2 * crossings D + 9 * n ∧ n % 3 = 0)) :=
  CC.lower_of_good good 1203 42 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) n D
theorem lower_even (n : Nat) (D : BookDrawing 9 n 3) : 3 * (n * n) ≤ 2 * crossings D + 9 * n + 18 := by
  have h1 := (lower n D).1
  have h2 := K6.mul_self_mod n
  omega

/-- The 3-page crossing number `c` of `K_{9,n}` satisfies `(3 n² - 9 n - 18) / 2 ≤ c ≤ 9 ⌊(n - 1) (n - 2) / 6⌋`. -/
theorem crossing_number_K9n (n c : Nat) (h : IsBookCrossingNumber 9 n 3 c) : 3 * (n * n) ≤ 2 * c + 9 * n + 18 ∧ c ≤ 9 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨⟨D, hD⟩, hmin⟩ := h
  constructor
  · rw [← hD]; exact lower_even n D
  · exact Nat.le_trans (hmin (Flag.drawing 9 n)) (Flag.drawing_crossings 9 n)

/-- For `n ≥ 1203` the 3-page crossing number of `K_{9,n}` is `9 ⌊(n - 1) (n - 2) / 6⌋ = 3 n (n - 3) / 2` if `n` is divisible by 3, and larger than `3 n (n - 3) / 2` otherwise. -/
theorem crossing_number_K9n_large (n c : Nat) (hn : 1203 ≤ n) (h : IsBookCrossingNumber 9 n 3 c) :
    (n % 3 = 0 → c = 9 * ((n - 1) * (n - 2) / 6)) ∧ (n % 3 ≠ 0 → 3 * (n * n) + 2 ≤ 2 * c + 9 * n) := by
  have h0 := (crossing_number_K9n n c h).2
  obtain ⟨⟨D, hD⟩, -⟩ := h
  have h1 := (lower n D).2 hn
  have h2 := K6.mul_self_mod n
  have h3 := K6.closed n (by omega)
  rw [hD] at h1
  constructor
  · intro h4
    apply Nat.le_antisymm h0
    obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    have h5 := K6.mul_self_mod k
    have e : 3 * k * (3 * k) = 9 * (k * k) := by grind
    rw [e] at h1 h3
    omega
  · intro h4; omega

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
    · have := K6.closed n h4; omega
  exact ⟨lower_arith 3 2 27 (by decide) ε hε n c hn (by omega),
    upper_arith 3 2 0 (by decide) ε hε n c (Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) hn) (by simpa using h3)⟩
end BookCrossing.K9
