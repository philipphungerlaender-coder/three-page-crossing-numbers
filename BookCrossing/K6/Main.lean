import BookCrossing.K6.Facts
import BookCrossing.K6.Pairs
import BookCrossing.K6.Diagonal
import BookCrossing.K6.Rows
import BookCrossing.K6.List1
import BookCrossing.K6.List2
import BookCrossing.Flag.Upper
import BookCrossing.Limit
/-!
# The 3-page crossing number of `K_{6,n}`

Main results: `crossing_number_K6n` (for all `n`, bounds that differ by at most 3), `crossing_number_K6n_large` (exact value for `n ≥ 303`) and `limit_K6n`.
-/
namespace BookCrossing.K6
open BookCrossing BookCrossing.Check BookCrossing.Cyclic

theorem good : C6.Good h K al 1 3 S a1 a2 L1 L2 where
  small := by decide
  ok := ok
  geo := geo
  kT := rfl
  lam := by decide
  cap := fun d hd => cap d (Nat.lt_succ_of_le hd)
  pairs := pairs
  diag := diag
  first := first
  ok1 := ok1
  ok2 := ok2
  near1 := fun d hd => near1 d (Nat.lt_succ_of_le hd)
  near2 := fun d hd => near2 d (Nat.lt_succ_of_le hd)
  self1 := self1
  self2 := self2

theorem mul_self_mod (n : Nat) : n * n % 2 = n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.mul_mod, h]
theorem closed (n : Nat) (hn : 2 ≤ n) : (n - 1) * (n - 2) + 3 * n = n * n + 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have e1 : k + 2 - 1 = k + 1 := rfl
  have e2 : k + 2 - 2 = k := rfl
  rw [e1, e2]; grind

theorem lower (n : Nat) (D : BookDrawing 6 n 3) :
    n * n ≤ 2 * crossings D + 3 * n + 5 ∧ (303 ≤ n → n * n + 1 ≤ 2 * crossings D + 3 * n ∨ (n * n ≤ 2 * crossings D + 3 * n ∧ n % 3 = 0)) := by
  have h := CC.lower_of_good good 303 35 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) n D
  rw [Nat.one_mul] at h; exact h

/-- The 3-page crossing number `c` of `K_{6,n}` satisfies `(n² - 3 n - 4) / 2 ≤ c ≤ 3 ⌊(n - 1) (n - 2) / 6⌋`. -/
theorem crossing_number_K6n (n c : Nat) (h : IsBookCrossingNumber 6 n 3 c) : n * n ≤ 2 * c + 3 * n + 4 ∧ c ≤ 3 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨⟨D, hD⟩, hmin⟩ := h
  constructor
  · have h1 := (lower n D).1
    have h2 := mul_self_mod n
    rw [hD] at h1; omega
  · exact Nat.le_trans (hmin (Flag.drawing 6 n)) (Flag.drawing_crossings 6 n)

/-- For `n ≥ 303` the 3-page crossing number of `K_{6,n}` is `3 ⌊(n - 1) (n - 2) / 6⌋`. -/
theorem crossing_number_K6n_large (n c : Nat) (hn : 303 ≤ n) (h : IsBookCrossingNumber 6 n 3 c) : c = 3 * ((n - 1) * (n - 2) / 6) := by
  have h0 := (crossing_number_K6n n c h).2
  obtain ⟨⟨D, hD⟩, -⟩ := h
  have h1 := (lower n D).2 hn
  have h2 := mul_self_mod n
  have h3 := closed n (by omega)
  rw [hD] at h1
  apply Nat.le_antisymm h0
  rcases h1 with h1 | ⟨h1, h4⟩
  · omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    have h5 := mul_self_mod k
    have e : 3 * k * (3 * k) = 9 * (k * k) := by grind
    rw [e] at h1 h3
    omega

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
    · have := closed n h4; omega
  exact ⟨lower_arith 1 2 7 (by decide) ε hε n c hn (by omega),
    upper_arith 1 2 0 (by decide) ε hε n c (Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) hn) (by simpa using h3)⟩
end BookCrossing.K6
