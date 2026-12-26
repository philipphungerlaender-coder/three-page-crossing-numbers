import BookCrossing.Full.Exact
/-! # The complete answer for all large `m` and `n` -/
namespace BookCrossing

/-- For all sufficiently large `m` and `n`, the 3-page crossing number of `K_{m,n}` is `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋` if and only if
neither `m` nor `n` leaves the remainder 1 modulo 3, or exactly one of them leaves the remainder 1 and the other one is divisible by 3 and smaller. -/
theorem crossing_number_Kmn_eq_iff : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → N ≤ n → IsBookCrossingNumber m n 3 c →
    (c = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ↔
      (m % 3 ≠ 1 ∧ n % 3 ≠ 1) ∨ (m % 3 = 1 ∧ n % 3 = 0 ∧ n < m) ∨ (n % 3 = 1 ∧ m % 3 = 0 ∧ m < n)) := Stable.optimal_iff
end BookCrossing
