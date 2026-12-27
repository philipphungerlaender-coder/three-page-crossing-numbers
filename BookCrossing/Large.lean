import BookCrossing.Gain
/-! # The results for all large `m` and `n` -/
namespace BookCrossing

/-- For all sufficiently large `m` and `n`, the 3-page crossing number of `K_{m,n}` is `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋` if and only if
neither `m` nor `n` leaves the remainder 1 modulo 3, or exactly one of them leaves the remainder 1 and the other one is divisible by 3 and smaller. -/
theorem crossing_number_Kmn_eq_iff : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → N ≤ n → IsBookCrossingNumber m n 3 c →
    (c = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ↔
      (m % 3 ≠ 1 ∧ n % 3 ≠ 1) ∨ (m % 3 = 1 ∧ n % 3 = 0 ∧ n < m) ∨ (n % 3 = 1 ∧ m % 3 = 0 ∧ m < n)) := Stable.optimal_iff

/-- For all `4 ≤ m ≤ n`, the 3-page crossing number of `K_{m,n}` is at most `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋ - gain m n`. -/
theorem crossing_number_Kmn_upper (m n c : Nat) (hm : 4 ≤ m) (hmn : m ≤ n) (h : IsBookCrossingNumber m n 3 c) :
    c + gain m n ≤ (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := gain_upper hm hmn h

/-- For all sufficiently large `m ≤ n`, the 3-page crossing number of `K_{m,n}` is `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋ - gain m n` if `m` does not leave the remainder 1 modulo 3.
If `m` leaves the remainder 1, this holds for `n ≤ (p / q) m²`, where `p / q` is smaller than `26 / 27`, `17 / 18` and `40 / 33` if `n` leaves the remainder 0, 1 and 2 modulo 3. -/
theorem crossing_number_Kmn_exact (p q : Nat) : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → m ≤ n →
    m % 3 ≠ 1 ∨ (q * n ≤ p * (m * m) ∧ (n % 3 = 0 ∧ 27 * p < 26 * q ∨ n % 3 = 1 ∧ 18 * p < 17 * q ∨ n % 3 = 2 ∧ 33 * p < 40 * q)) → IsBookCrossingNumber m n 3 c →
    c + gain m n = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := gain_exact p q

/-- Beyond this bound the formula is not optimal: for all sufficiently large `m ≤ n` with `m ≡ 1 (mod 3)` and `n ≥ (p / q) m²`, the 3-page crossing number of `K_{m,n}` is smaller than `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋ - gain m n`
if `p / q` is larger than `26 / 27`, `17 / 18` and `40 / 33` for `n` with the remainder 0, 1 and 2 modulo 3. -/
theorem crossing_number_Kmn_beyond (p q : Nat) : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → m ≤ n → m % 3 = 1 →
    p * (m * m) ≤ q * n → n % 3 = 0 ∧ 26 * q < 27 * p ∨ n % 3 = 1 ∧ 17 * q < 18 * p ∨ n % 3 = 2 ∧ 40 * q < 33 * p → IsBookCrossingNumber m n 3 c →
    c + gain m n < (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := gain_beyond p q

/-- When do groups of almost the same size (`i = 0`) suffice? The threshold for `n / m²` is `4 - 8 √2 / 3 = 0.2287…` if `n` leaves the remainder 0 or 1 modulo 3, and `4 / 9` if `n` leaves the remainder 2.
For all sufficiently large `m ≤ n` with `m ≡ 1 (mod 3)`: if `n ≤ (p / q) m²` with `p / q` below the threshold, the 3-page crossing number of `K_{m,n}` is `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋ - saving m n 0 k l` for suitable `k, l ≤ m / 3`;
if `n ≥ (p / q) m²` with `p / q` above the threshold, it is smaller than each of these numbers. For `p ≤ q`, the inequality `72 p q < 16 q² + 9 p²` means that `p / q` is below `4 - 8 √2 / 3`. -/
theorem crossing_number_Kmn_threshold (p q : Nat) : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → m ≤ n → m % 3 = 1 → IsBookCrossingNumber m n 3 c →
    (q * n ≤ p * (m * m) → (n % 3 ≠ 2 ∧ p < q ∧ 72 * (p * q) < 16 * (q * q) + 9 * (p * p)) ∨ (n % 3 = 2 ∧ 9 * p < 4 * q) →
      ∃ k l : Nat, k ≤ m / 3 ∧ l ≤ m / 3 ∧ c + saving m n 0 k l = ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) : Nat)) ∧
    (p * (m * m) ≤ q * n → (n % 3 ≠ 2 ∧ 16 * (q * q) + 9 * (p * p) < 72 * (p * q)) ∨ (n % 3 = 2 ∧ 4 * q < 9 * p) →
      ∀ k l : Nat, k ≤ m / 3 → l ≤ m / 3 → c + saving m n 0 k l < ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) : Nat)) := gain_threshold p q
end BookCrossing
