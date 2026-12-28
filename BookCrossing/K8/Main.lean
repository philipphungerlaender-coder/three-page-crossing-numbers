import BookCrossing.K8.Lower
import BookCrossing.K8.Better
import BookCrossing.Flag.Upper
import BookCrossing.Limit
/-!
# The 3-page crossing number of `K_{8,n}`

Main results: `crossing_number_K8n_exact` (the exact value for `n ≥ 24`), `crossing_number_K8_23`, `crossing_number_K8n` (bounds for all `n`) and `limit_K8n`.
The lower bounds are proved in `Lower.lean`, the drawings are in `Better.lean` and `Flag/Upper.lean`.
-/
namespace BookCrossing.K8
open BookCrossing

/-- The 3-page crossing number `c` of `K_{8,n}` satisfies `(7 n² - 21 n - 70) / 6 ≤ c ≤ 7 ⌊(n - 1) (n - 2) / 6⌋`. -/
theorem crossing_number_K8n (n c : Nat) (h : IsBookCrossingNumber 8 n 3 c) : 7 * (n * n) ≤ 6 * c + 21 * n + 70 ∧ c ≤ 7 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨⟨D, hD⟩, hmin⟩ := h
  refine ⟨?_, ?_⟩
  · rw [← hD]; exact lower_bound n D
  · exact Nat.le_trans (hmin (Flag.drawing 8 n)) (Flag.drawing_crossings 8 n)

theorem mul_self_mod (n : Nat) : n * n % 2 = n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.mul_mod, h]
theorem expand (n : Nat) (hn : 2 ≤ n) : (n - 1) * (n - 2) + 3 * n = n * n + 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have e1 : k + 2 - 1 = k + 1 := rfl
  have e2 : k + 2 - 2 = k := rfl
  rw [e1, e2]; grind

/-- For all `n ≥ 24` the 3-page crossing number of `K_{8,n}` is smaller than `7 ⌊(n - 1) (n - 2) / 6⌋`: by 1 if `n ≡ 0`, by 3 if `n ≡ 1`, and by 2 if `n ≡ 2` modulo 3. -/
theorem crossing_number_K8n_exact (n c : Nat) (hn : 24 ≤ n) (h : IsBookCrossingNumber 8 n 3 c) :
    c + (if n % 3 = 0 then 1 else if n % 3 = 1 then 3 else 2) = 7 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨⟨D, hD⟩, hmin⟩ := h
  have h1 := lower_bound_large n hn D
  rw [hD] at h1
  obtain ⟨D', h2⟩ := better n (by omega)
  have h3 := hmin D'
  have h4 := expand n (by omega)
  have h5 := mul_self_mod n
  have h6 : n * n % 3 = (n % 3) * (n % 3) % 3 := Nat.mul_mod n n 3
  unfold Finite.B8 Finite.r8 at h1
  generalize (n - 1) * (n - 2) = p at *
  generalize n * n = q at *
  have h7 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h7 with h7 | h7 | h7 <;> rw [h7] at h1 h2 h6 ⊢ <;> simp at h1 h2 h6 ⊢ <;> omega

/-- The 3-page crossing number of `K_{8,23}` is 535, so `crossing_number_K8n_exact` does not hold for `n = 23`. -/
theorem crossing_number_K8_23 : IsBookCrossingNumber 8 23 3 535 := ⟨drawing23, lower_bound_23⟩

/-- Asymptotically the 3-page crossing number of `K_{8,n}` is `7 n² / 6`: for every `ε > 0` the quotient `c / n²` differs from `7 / 6` by less than `ε` for all large `n`. -/
theorem limit_K8n (ε : Rat) (hε : 0 < ε) : ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ c : Nat, IsBookCrossingNumber 8 n 3 c →
    7 / 6 - ε < (c : Rat) / ((n : Rat) * n) ∧ (c : Rat) / ((n : Rat) * n) < 7 / 6 + ε := by
  refine ⟨(91 + 1) * ε.den, fun n hn c h => ?_⟩
  obtain ⟨h1, h2⟩ := crossing_number_K8n n c h
  have h0 : 0 < n := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) ε.den_pos) hn
  have h3 : 6 * c ≤ 7 * (n * n) := by
    have h4 : 6 * ((n - 1) * (n - 2) / 6) ≤ n * n := Nat.le_trans (Nat.mul_div_le _ 6) (Nat.mul_le_mul (Nat.sub_le n 1) (Nat.sub_le n 2))
    omega
  exact ⟨lower_arith 7 6 91 (by decide) ε hε n c hn (by omega),
    upper_arith 7 6 0 (by decide) ε hε n c (Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) hn) (by simpa using h3)⟩
end BookCrossing.K8
