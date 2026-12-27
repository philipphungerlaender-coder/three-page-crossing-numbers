import BookCrossing.Wide.Order
import BookCrossing.Lower.Ratio
import BookCrossing.Square.Widest
import BookCrossing.Ratio.Above
import BookCrossing.One.Order
import BookCrossing.Limit
/-! # The results for all large `m` and `n` -/
namespace BookCrossing

/-- For all sufficiently large `m` and `n`, the 3-page crossing number of `K_{m,n}` is `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋` if and only if
neither `m` nor `n` leaves the remainder 1 modulo 3, or exactly one of them leaves the remainder 1 and the other one is divisible by 3 and smaller. -/
theorem crossing_number_Kmn_eq_iff : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → N ≤ n → IsBookCrossingNumber m n 3 c →
    (c = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ↔
      (m % 3 ≠ 1 ∧ n % 3 ≠ 1) ∨ (m % 3 = 1 ∧ n % 3 = 0 ∧ n < m) ∨ (n % 3 = 1 ∧ m % 3 = 0 ∧ m < n)) := Stable.optimal_iff

/-- `k (k - 1) / 2` for `e = 0`, and `⌊(k - e) ^ 2 / 4⌋` for `e ≥ 1` (this is 0 for `k ≤ e`) -/
def bonus (e k : Nat) : Nat := if e = 0 then k * (k - 1) / 2 else (k - e) * (k - e) / 4

/-- The number of crossings saved by a drawing for `m ≡ 1 (mod 3)`, compared with `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋`. One group of the second part has `n0 = n / 3 - i` vertices, the other two groups
have `n1 = ⌊(n - n0) / 2⌋` and `n2 = ⌈(n - n0) / 2⌉` vertices, and `k` and `l` are the numbers of edges on another page at the two corners. -/
def saving (m n i k l : Nat) : Int :=
  let a : Int := (m / 3 : Nat)
  let n0 := n / 3 - i; let n1 := (n - n0) / 2; let n2 := (n - n0 + 1) / 2
  (k + l) * n0 - a * (k * ((k : Int) - (n2 - n0 : Nat)) + l * ((l : Int) - (n1 - n0 : Nat))) - k * l + (max (bonus (n2 - n0) k) (bonus (n1 - n0) l) : Nat)
    - (a * a + a - 1) * ((n0 * (n0 - 1) / 2 + n1 * (n1 - 1) / 2 + n2 * (n2 - 1) / 2 : Nat) - ((n - 1) * (n - 2) / 6 : Nat))

/-- the maximum of `F 0, F 1, …, F r` -/
def maxUpTo (F : Nat → Int) : Nat → Int
  | 0 => F 0
  | r + 1 => max (maxUpTo F r) (F (r + 1))

/-- How many crossings are saved compared with `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋`; here `m ≤ n`. For `m ≡ 1 (mod 3)` this is the maximum of `saving m n i k l` over `i ≤ 2` and all `k, l`, where `k, l ≤ m / 3` if `i = 0`. -/
def gain (m n : Nat) : Nat :=
  if m % 3 = 1 then (maxUpTo (fun i => maxUpTo (fun k => maxUpTo (fun l => saving m n i k l) (if i = 0 then m / 3 else n)) (if i = 0 then m / 3 else n)) 2).toNat
  else if m % 3 = 2 ∧ n % 3 = 1 then 2 * (m / 3) - 1
  else 0

theorem saving_eq (m n i k l : Nat) : saving m n i k l = Ratio.wide m n i k l := rfl
theorem maxUpTo_eq (F : Nat → Int) : ∀ r, maxUpTo F r = Ratio.top F r
  | 0 => rfl
  | r + 1 => by show max (maxUpTo F r) _ = max (Ratio.top F r) _; rw [maxUpTo_eq F r]
theorem gain_eq (m n : Nat) : gain m n = Ratio.most m n := by
  unfold gain Ratio.most Ratio.reach
  simp only [saving_eq, maxUpTo_eq]

/-- For all `4 ≤ m ≤ n`, the 3-page crossing number of `K_{m,n}` is at most `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋ - gain m n`. -/
theorem crossing_number_Kmn_upper (m n c : Nat) (hm : 4 ≤ m) (hmn : m ≤ n) (h : IsBookCrossingNumber m n 3 c) :
    c + gain m n ≤ (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  rw [gain_eq]; exact Ratio.upper_most hm hmn h

/-- For all sufficiently large `m ≤ n`, the 3-page crossing number of `K_{m,n}` is `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋ - gain m n` if `m` does not leave the remainder 1 modulo 3 or if `n ≤ 7 m² / 8`. -/
theorem crossing_number_Kmn_exact : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → m ≤ n → m % 3 ≠ 1 ∨ 8 * n ≤ 7 * (m * m) → IsBookCrossingNumber m n 3 c →
    c + gain m n = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  simp only [gain_eq]; exact Stable.exact_most

/-- When do groups of almost the same size (`i = 0`) suffice? The threshold for `n / m²` is `4 - 8 √2 / 3 = 0.2287…` if `n` leaves the remainder 0 or 1 modulo 3, and `4 / 9` if `n` leaves the remainder 2.
For all sufficiently large `m ≤ n` with `m ≡ 1 (mod 3)`: if `n ≤ (p / q) m²` with `p / q` below the threshold, the 3-page crossing number of `K_{m,n}` is `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋ - saving m n 0 k l` for suitable `k, l ≤ m / 3`;
if `n ≥ (p / q) m²` with `p / q` above the threshold, it is smaller than each of these numbers. For `p ≤ q`, the inequality `72 p q < 16 q² + 9 p²` means that `p / q` is below `4 - 8 √2 / 3`. -/
theorem crossing_number_Kmn_threshold (p q : Nat) : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → m ≤ n → m % 3 = 1 → IsBookCrossingNumber m n 3 c →
    (q * n ≤ p * (m * m) → (n % 3 ≠ 2 ∧ p < q ∧ 72 * (p * q) < 16 * (q * q) + 9 * (p * p)) ∨ (n % 3 = 2 ∧ 9 * p < 4 * q) →
      ∃ k l : Nat, k ≤ m / 3 ∧ l ≤ m / 3 ∧ c + saving m n 0 k l = ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) : Nat)) ∧
    (p * (m * m) ≤ q * n → (n % 3 ≠ 2 ∧ 16 * (q * q) + 9 * (p * p) < 72 * (p * q)) ∨ (n % 3 = 2 ∧ 4 * q < 9 * p) →
      ∀ k l : Nat, k ≤ m / 3 → l ≤ m / 3 → c + saving m n 0 k l < ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) : Nat)) := by
  obtain ⟨N1, h1⟩ := Stable.exact_below p q
  obtain ⟨N2, h2⟩ := Ratio.above_all p q
  refine ⟨N1 + N2 + 4, fun m n c hN hmn hm hc => ⟨fun hn hr => ?_, fun hn hr k l hk hl => ?_⟩⟩
  · have h := h1 m n c (by omega) hmn (Or.inr ⟨hn, hr⟩) hc
    obtain ⟨k, l, hk, hl, g⟩ := (Ratio.gain_one (n := n) hm).1
    refine ⟨k, l, hk, hl, ?_⟩
    rw [saving_eq, Ratio.wide_zero m n k l (by omega), ← g, ← h, Int.natCast_add]
  · have h := h2 m n c (by omega) hm hr hn hc
    have g := (Ratio.gain_one (n := n) hm).2 k l hk hl
    rw [saving_eq, Ratio.wide_zero m n k l (by omega)]
    have h3 := Int.ofNat_lt.2 h
    rw [Int.natCast_add] at h3
    omega

end BookCrossing
