import BookCrossing.K8.Lower
import BookCrossing.K8.Better
import BookCrossing.K8.Few
import BookCrossing.Flag.Upper
import BookCrossing.Limit
/-!
# The 3-page crossing number of `K_{8,n}`

Main results: `crossing_number_K8n_exact` (the exact value for all `n`) and `limit_K8n`.
The lower bounds are proved in `Lower.lean` for `n ≥ 7` and in `Few.lean` for `n = 4`, `5`, `6`. The drawings are in `Better.lean`.
-/
namespace BookCrossing.K8
open BookCrossing

/-- upper bound for all `n` -/
theorem upper (n c : Nat) (h : IsBookCrossingNumber 8 n 3 c) : c ≤ formula n := by
  by_cases hn : 4 ≤ n
  · obtain ⟨D, hD⟩ := drawing n hn
    rw [← hD]; exact h.2 D
  · have h1 := Nat.le_trans (h.2 (Flag.drawing 8 n)) (Flag.drawing_crossings 8 n)
    have key : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases key with rfl | rfl | rfl | rfl <;> exact Nat.le_trans h1 (by decide)

theorem mul_self_mod (n : Nat) : n * n % 2 = n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.mul_mod, h]
theorem expand (n : Nat) (hn : 2 ≤ n) : (n - 1) * (n - 2) + 3 * n = n * n + 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have e1 : k + 2 - 1 = k + 1 := rfl
  have e2 : k + 2 - 2 = k := rfl
  rw [e1, e2]; grind

/-- the conditions of `lower_bound_at` for the numbers `formula n` -/
theorem small : ∀ n, n < 24 → 7 ≤ n → 6 * (formula n : Int) - 7 * ((n : Int) * n) + 21 * n ≤ -3 ∧ 6 * (formula n : Int) - 7 * ((n : Int) * n) + 21 * n ≤ (Finite.r8 n : Int) - 6 ∧
    ∀ k, k < 13 → 3 * k ≤ n → 6 * (formula n : Int) - 7 * ((n : Int) * n) + 21 * n ≤ LB (n - 3 * k) + 12 * (k : Int) := by decide +kernel
/-- the lower bound for all `n` -/
theorem lower (n : Nat) (D : BookDrawing 8 n 3) : formula n ≤ crossings D := by
  by_cases h24 : 24 ≤ n
  · have h1 := lower_bound_large n h24 D
    have h4 := expand n (by omega)
    have h5 := mul_self_mod n
    have h6 : n * n % 3 = (n % 3) * (n % 3) % 3 := Nat.mul_mod n n 3
    rw [formula_large h24]
    unfold Finite.B8 Finite.r8 at h1
    generalize (n - 1) * (n - 2) = p at *
    generalize n * n = q at *
    have h7 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases h7 with h7 | h7 | h7 <;> rw [h7] at h1 h6 ⊢ <;> simp at h1 h6 ⊢ <;> omega
  by_cases h7 : 7 ≤ n
  · obtain ⟨h1, h2, h3⟩ := small n (by omega) h7
    exact lower_bound_at n (formula n) (by omega) h1 h2 h3 D
  · have key : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases key with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact few4 D
    · exact few5 D
    · exact few6 D

/-- For all `n` the 3-page crossing number of `K_{8,n}` is `formula n`. -/
theorem crossing_number_K8n_exact (n c : Nat) (h : IsBookCrossingNumber 8 n 3 c) : c = formula n := by
  refine Nat.le_antisymm (upper n c h) ?_
  obtain ⟨⟨D, hD⟩, -⟩ := h
  rw [← hD]; exact lower n D

/-- The 3-page crossing number `c` of `K_{8,n}` satisfies `(7 n² - 21 n - 16) / 6 ≤ c`. There is equality for `n = 16`. -/
theorem crossing_number_K8n_lower (n c : Nat) (h : IsBookCrossingNumber 8 n 3 c) : 7 * (n * n) ≤ 6 * c + 21 * n + 16 := by
  rw [crossing_number_K8n_exact n c h]
  by_cases h24 : 24 ≤ n
  · have h4 := expand n (by omega)
    have h5 := mul_self_mod n
    have h6 : n * n % 3 = (n % 3) * (n % 3) % 3 := Nat.mul_mod n n 3
    rw [formula_large h24]
    generalize (n - 1) * (n - 2) = p at *
    generalize n * n = q at *
    have h7 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases h7 with h7 | h7 | h7 <;> rw [h7] at h6 ⊢ <;> simp at h6 ⊢ <;> omega
  · have key : ∀ k, k < 24 → 7 * (k * k) ≤ 6 * formula k + 21 * k + 16 := by decide
    exact key n (by omega)

/-- Asymptotically the 3-page crossing number of `K_{8,n}` is `7 n² / 6`: for every `ε > 0` the quotient `c / n²` differs from `7 / 6` by less than `ε` for all large `n`. -/
theorem limit_K8n (ε : Rat) (hε : 0 < ε) : ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ c : Nat, IsBookCrossingNumber 8 n 3 c →
    7 / 6 - ε < (c : Rat) / ((n : Rat) * n) ∧ (c : Rat) / ((n : Rat) * n) < 7 / 6 + ε := by
  refine ⟨(45 + 1) * ε.den, fun n hn c h => ?_⟩
  have h1 := crossing_number_K8n_lower n c h
  have h2 : c ≤ 7 * ((n - 1) * (n - 2) / 6) := Nat.le_trans (upper n c h) (Nat.sub_le _ _)
  have h0 : 0 < n := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) ε.den_pos) hn
  have h3 : 6 * c ≤ 7 * (n * n) := by
    have h4 : 6 * ((n - 1) * (n - 2) / 6) ≤ n * n := Nat.le_trans (Nat.mul_div_le _ 6) (Nat.mul_le_mul (Nat.sub_le n 1) (Nat.sub_le n 2))
    omega
  exact ⟨lower_arith 7 6 45 (by decide) ε hε n c hn (by omega),
    upper_arith 7 6 0 (by decide) ε hε n c (Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) hn) (by simpa using h3)⟩
end BookCrossing.K8
