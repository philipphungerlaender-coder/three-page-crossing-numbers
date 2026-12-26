import BookCrossing.Full.Exact
import BookCrossing.Sharp.Best
import BookCrossing.Limit
/-! # The results for all large `m` and `n` -/
namespace BookCrossing

/-- For all sufficiently large `m` and `n`, the 3-page crossing number of `K_{m,n}` is `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋` if and only if
neither `m` nor `n` leaves the remainder 1 modulo 3, or exactly one of them leaves the remainder 1 and the other one is divisible by 3 and smaller. -/
theorem crossing_number_Kmn_eq_iff : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → N ≤ n → IsBookCrossingNumber m n 3 c →
    (c = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ↔
      (m % 3 ≠ 1 ∧ n % 3 ≠ 1) ∨ (m % 3 = 1 ∧ n % 3 = 0 ∧ n < m) ∨ (n % 3 = 1 ∧ m % 3 = 0 ∧ m < n)) := Stable.optimal_iff

/-- How many crossings are saved compared with `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋`; here `m ≤ n`. -/
def gain (m n : Nat) : Nat :=
  if m % 3 = 1 ∧ n % 3 = 1 then max (n / 3) (2 * (n / 3) - m / 3 - 1)
  else if m % 3 = 1 ∧ n % 3 = 2 then 2 * (n / 3) - 1
  else if m % 3 = 1 ∧ n % 3 = 0 then 2 * (n / 3 - m / 3) - 1
  else if m % 3 = 2 ∧ n % 3 = 1 then 2 * (m / 3) - 1
  else 0

theorem gain_eq (m n : Nat) : gain m n = Stable.gain m n := by
  unfold gain Stable.gain
  have hn : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  by_cases h : m % 3 = 1
  · rcases hn with e | e | e <;> simp [h, e]
  · simp [h]

/-- For all `4 ≤ m ≤ n`, the 3-page crossing number of `K_{m,n}` is at most `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋ - gain m n`. -/
theorem crossing_number_Kmn_upper (m n c : Nat) (hm : 4 ≤ m) (hmn : m ≤ n) (h : IsBookCrossingNumber m n 3 c) :
    c + gain m n ≤ (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  rw [gain_eq]; exact Stable.upper_exact hm hmn h

/-- For all sufficiently large `m ≤ n`, the 3-page crossing number of `K_{m,n}` is `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋ - gain m n`
if `m` does not leave the remainder 1 modulo 3, or if `n ≤ (2 - ε) m`, or if `n` is divisible by 3 and `n ≤ (3 - ε) m`. -/
theorem crossing_number_Kmn_exact (ε : Rat) (hε : 0 < ε) : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → m ≤ n →
    m % 3 ≠ 1 ∨ (n : Rat) ≤ (2 - ε) * m ∨ (n % 3 = 0 ∧ (n : Rat) ≤ (3 - ε) * m) → IsBookCrossingNumber m n 3 c →
    c + gain m n = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨N, h⟩ := Stable.exact_values_best ε.den
  refine ⟨N, fun m n c hm hmn r hc => ?_⟩
  rw [gain_eq]
  refine h m n c hm hmn (fun e => ?_) hc
  have e1 := one_le_mul_den ε hε
  have d0 : (0 : Rat) ≤ (ε.den : Rat) := by exact_mod_cast Nat.zero_le ε.den
  have m0 : (0 : Rat) ≤ (m : Rat) := by exact_mod_cast Nat.zero_le m
  have q := Rat.mul_le_mul_of_nonneg_right e1 m0
  have k2 : (n : Rat) ≤ (2 - ε) * m → ε.den * n + m ≤ 2 * (ε.den * m) := fun r => by
    have p := Rat.mul_le_mul_of_nonneg_left r d0
    have k : (ε.den : Rat) * n + m ≤ 2 * ((ε.den : Rat) * m) := by grind
    exact_mod_cast k
  have k3 : (n : Rat) ≤ (3 - ε) * m → ε.den * n + m ≤ 3 * (ε.den * m) := fun r => by
    have p := Rat.mul_le_mul_of_nonneg_left r d0
    have k : (ε.den : Rat) * n + m ≤ 3 * ((ε.den : Rat) * m) := by grind
    exact_mod_cast k
  rcases r with r | r | ⟨r0, r⟩
  · exact absurd e r
  · have := k2 r
    split <;> omega
  · have := k3 r
    rw [ite_eq_left r0]; exact this
end BookCrossing
