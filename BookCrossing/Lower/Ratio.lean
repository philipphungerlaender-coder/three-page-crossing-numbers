import BookCrossing.Lower.Assemble
import BookCrossing.Lower.Main
import BookCrossing.Ratio.All
/-!
# The 3-page crossing number of `K_{m,n}` for all large `m ≤ n`

* `lower_ratio`: the lower bound for `m = 3 a + 1` and `m ≤ n ≤ K m`
* `exact_all`: the crossing number for all sufficiently large `m ≤ n`, where `n ≤ K m` is needed if `m` leaves the remainder 1 modulo 3
-/
namespace BookCrossing.Ratio
open BookCrossing

/-- **The lower bound** for `m = 3 a + 1` and bounded `n / m`. -/
theorem lower_ratio : LowerRatio := Stable.lower_ratio_of fun _ _ _ _ _ _ _ _ _ _ _ _ _ h z hm _ hn2 => h.lower z hm hn2
/-- **The exact values**: for every `K` there is an `N` such that for all `m` and `n` with `N ≤ m ≤ n` the 3-page crossing number of `K_{m,n}` is `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋ - gain m n`,
where `n ≤ K m` is needed if `m` leaves the remainder 1 modulo 3. -/
theorem exact_all (K : Nat) : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → m ≤ n → (m % 3 = 1 → n ≤ K * m) → IsBookCrossingNumber m n 3 c →
    c + gain m n = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := exact_all_of lower_ratio K
end BookCrossing.Ratio
