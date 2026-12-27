import BookCrossing.Ratio.Final
import BookCrossing.Exact.Values
/-!
# The 3-page crossing number of `K_{m,n}` for all large `m ≤ n`, where `n / m` has to be bounded if `m` leaves the remainder 1 modulo 3
-/
namespace BookCrossing.Ratio
open BookCrossing BookCrossing.Num

theorem gain_other {m n : Nat} (e : m % 3 ≠ 1) : gain m n = Stable.gain m n := by unfold gain Stable.gain; rw [ite_eq_right e, ite_eq_right e]
/-- **The upper bound** for all `4 ≤ m ≤ n`. -/
theorem upper_all {m n c : Nat} (hm : 4 ≤ m) (hmn : m ≤ n) (hc : IsBookCrossingNumber m n 3 c) : c + gain m n ≤ (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  by_cases e : m % 3 = 1
  · exact gain_le hm hmn e hc
  · rw [gain_other e]; exact Stable.upper_exact hm hmn hc
/-- **The exact values**: for all sufficiently large `m ≤ n` the 3-page crossing number of `K_{m,n}` is `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋ - gain m n`, where `n ≤ K m` is needed if `m`
leaves the remainder 1 modulo 3. -/
theorem exact_all_of (low : LowerRatio) (K : Nat) : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → m ≤ n → (m % 3 = 1 → n ≤ K * m) → IsBookCrossingNumber m n 3 c →
    c + gain m n = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨N1, h1⟩ := gain_of (K := K) low
  obtain ⟨N2, h2⟩ := Stable.exact_values_best 1
  refine ⟨N1 + N2, fun m n c hm hmn hn hc => ?_⟩
  by_cases e : m % 3 = 1
  · exact h1 m n c (by omega) hmn (hn e) e hc
  · rw [gain_other e]
    exact h2 m n c (by omega) hmn (fun h => absurd h e) hc
end BookCrossing.Ratio
