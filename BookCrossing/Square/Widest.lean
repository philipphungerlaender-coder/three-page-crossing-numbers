import BookCrossing.Square.Range
import BookCrossing.Ratio.All
import BookCrossing.Ratio.Four
/-!
# One formula for all large `m ≤ n`, with `n ≤ 7 m² / 8` if `m` leaves the remainder 1 modulo 3

`Ratio.most m n` is the maximum of `Ratio.wide m n i k l` over `i ≤ 2` and all `k, l`, where `k, l ≤ m / 3` if `i = 0`.

* `upper_most`: the crossing number is at most `U - most m n` for all `4 ≤ m ≤ n`
* `exact_most`: it is equal to `U - most m n` for all sufficiently large `m ≤ n`, if `m % 3 ≠ 1` or `8 n ≤ 7 m²`
-/
namespace BookCrossing.Ratio
open BookCrossing BookCrossing.Num

/-- the bound for `k` and `l` in the maximum; larger numbers are not useful for `i ≥ 1` -/
def reach (m n i : Nat) : Nat := if i = 0 then m / 3 else n
/-- How many crossings are saved compared with `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋`; here `m ≤ n`. -/
def most (m n : Nat) : Nat :=
  if m % 3 = 1 then (top (fun i => top (fun k => top (fun l => wide m n i k l) (reach m n i)) (reach m n i)) 2).toNat
  else if m % 3 = 2 ∧ n % 3 = 1 then 2 * (m / 3) - 1
  else 0
theorem most_other {m n : Nat} (e : m % 3 ≠ 1) : most m n = gain m n := by unfold most gain; rw [ite_eq_right e, ite_eq_right e]
/-- for `m % 3 = 1` it is the largest one of the numbers `wide m n i k l` -/
theorem most_one {m n : Nat} (hm : m % 3 = 1) (hn : 3 ≤ n) : (∃ i k l, i ≤ 2 ∧ k ≤ reach m n i ∧ l ≤ reach m n i ∧ (most m n : Int) = wide m n i k l) ∧
    ∀ i k l, i ≤ 2 → k ≤ reach m n i → l ≤ reach m n i → wide m n i k l ≤ most m n := by
  have t1 : ∀ i k l, i ≤ 2 → k ≤ reach m n i → l ≤ reach m n i → wide m n i k l ≤ top (fun i => top (fun k => top (fun l => wide m n i k l) (reach m n i)) (reach m n i)) 2 := fun i k l h k1 l1 =>
    Int.le_trans (le_top (fun l => wide m n i k l) _ l l1) (Int.le_trans (le_top (fun k => top (fun l => wide m n i k l) (reach m n i)) _ k k1)
      (le_top (fun i => top (fun k => top (fun l => wide m n i k l) (reach m n i)) (reach m n i)) _ i h))
  have g : (most m n : Int) = top (fun i => top (fun k => top (fun l => wide m n i k l) (reach m n i)) (reach m n i)) 2 := by
    unfold most; rw [ite_eq_left hm]
    refine Int.toNat_of_nonneg ?_
    have h := t1 0 0 0 (by decide) (Nat.zero_le _) (Nat.zero_le _)
    rw [wide_zero m n 0 0 hn, w_zero] at h; exact h
  obtain ⟨i, i1, i2⟩ := top_eq (fun i => top (fun k => top (fun l => wide m n i k l) (reach m n i)) (reach m n i)) 2
  obtain ⟨k, k1, k2⟩ := top_eq (fun k => top (fun l => wide m n i k l) (reach m n i)) (reach m n i)
  obtain ⟨l, l1, l2⟩ := top_eq (fun l => wide m n i k l) (reach m n i)
  exact ⟨⟨i, k, l, i1, k1, l1, by rw [g, i2, k2, l2]⟩, fun i k l h k1 l1 => by rw [g]; exact t1 i k l h k1 l1⟩
/-- **The upper bound** for all `4 ≤ m ≤ n` -/
theorem upper_most {m n c : Nat} (hm : 4 ≤ m) (hmn : m ≤ n) (hc : IsBookCrossingNumber m n 3 c) : c + most m n ≤ (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  by_cases e : m % 3 = 1
  · obtain ⟨⟨i, k, l, i1, k1, l1, g⟩, _⟩ := most_one (n := n) e (by omega)
    have res : ((c + most m n : Nat) : Int) ≤ (((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) : Nat) : Int) := by
      rw [Int.natCast_add, g]
      rcases (by omega : i = 0 ∨ 1 ≤ i) with rfl | h
      · rw [wide_zero m n k l (by omega)]
        have h1 := (gain_one (n := n) e).2 k l k1 l1
        have h2 := Int.ofNat_le.2 (gain_le (by omega) hmn e hc)
        rw [Int.natCast_add] at h2
        omega
      · exact wide_upper e hm hmn h i1 hc k l
    exact_mod_cast res
  · rw [most_other e]; exact upper_all (by omega) hmn hc
end BookCrossing.Ratio

namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Ratio
/-- **The exact values**: for all sufficiently large `m ≤ n` the 3-page crossing number of `K_{m,n}` is `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋ - most m n`, where `8 n ≤ 7 m²` is needed if `m`
leaves the remainder 1 modulo 3. -/
theorem exact_most : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → m ≤ n → m % 3 ≠ 1 ∨ 8 * n ≤ 7 * (m * m) → IsBookCrossingNumber m n 3 c →
    c + most m n = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨N1, h1⟩ := lower_wide
  obtain ⟨N2, h2⟩ := Stable.exact_values_best 1
  refine ⟨N1 + N2 + 100, fun m n c hm hmn hn hc => ?_⟩
  by_cases e : m % 3 = 1
  · refine Nat.le_antisymm (upper_most (by omega) hmn hc) ?_
    obtain ⟨⟨D, hD⟩, _⟩ := hc
    obtain ⟨i, k, l, ⟨i1, i2, k1, l1⟩, h⟩ := h1 m n (by omega) hmn (hn.resolve_left fun g => g e) e D
    have r : k ≤ reach m n i ∧ l ≤ reach m n i := by
      unfold reach
      by_cases f : i = 0
      · rw [ite_eq_left f]; exact i2 f
      · rw [ite_eq_right f]; omega
    have g := (most_one (n := n) e (by omega)).2 i k l i1 r.1 r.2
    have res : (((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) : Nat) : Int) ≤ ((c + most m n : Nat) : Int) := by
      rw [U_cast (by omega) (by omega), Int.natCast_add, ← hD]; omega
    exact_mod_cast res
  · rw [most_other e, gain_other e]
    exact h2 m n c (by omega) hmn (fun h => absurd h e) hc
end BookCrossing.Stable
