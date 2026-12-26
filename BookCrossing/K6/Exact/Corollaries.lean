import BookCrossing.K6.Exact.Main
import BookCrossing.Averaging
import BookCrossing.Limit
/-! Consequences of `crossing_number_K6n_exact`: the bounds for all `n`, and a lower bound for `K_{m,n}` with `m ≥ 6`. -/
namespace BookCrossing.K6
open BookCrossing
namespace Exact

/-- For `n ≥ 18` the 3-page crossing number of `K_{6,n}` is `3 ⌊(n - 1) (n - 2) / 6⌋`. -/
theorem crossing_number_from_18 (n c : Nat) (hn : 18 ≤ n) (h : IsBookCrossingNumber 6 n 3 c) : c = 3 * ((n - 1) * (n - 2) / 6) := by
  have h1 := crossing_number_K6n_exact n c h
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h1; exact h1

/-- the bounds for all `n` -/
theorem bounds (n c : Nat) (h : IsBookCrossingNumber 6 n 3 c) : n * n ≤ 2 * c + 3 * n + 4 ∧ c ≤ 3 * ((n - 1) * (n - 2) / 6) := by
  have h1 := crossing_number_K6n_exact n c h
  rcases Nat.lt_or_ge n 18 with h2 | h2
  · have key : ∀ n, n < 18 → n * n + 2 * (if n = 10 ∨ n = 11 then 2 else if (4 ≤ n ∧ n ≤ 9) ∨ n = 13 ∨ n = 14 ∨ n = 16 ∨ n = 17 then 1 else 0) ≤ 2 * (3 * ((n - 1) * (n - 2) / 6)) + 3 * n + 4 := by decide
    have := key n h2
    omega
  · have h3 := crossing_number_from_18 n c h2 h
    have h4 := square n (by omega)
    refine ⟨?_, Nat.le_of_eq h3⟩
    have h5 : (n - 1) * (n - 2) < 6 * ((n - 1) * (n - 2) / 6) + 6 := by omega
    omega
end Exact
open Exact

/-- Every 3-page drawing of `K_{m,n}` with `m = d + 6` and `n ≥ 18` has at least `m (m - 1) / 10 * ⌊(n - 1) (n - 2) / 6⌋` crossings. -/
theorem lower_bound_general (n : Nat) (hn : 18 ≤ n) : ∀ (d : Nat) (D : BookDrawing (d + 6) n 3), (d + 6) * (d + 6 - 1) * ((n - 1) * (n - 2) / 6) ≤ 10 * crossings D := by
  have key : ∀ (d : Nat) (D : BookDrawing (d + 6) n 3), 1 * ((d + 6) * (d + 6 - 1)) * ((n - 1) * (n - 2) / 6) ≤ 10 * crossings D + 0 * ((d + 6) * (d + 6 - 1)) * 0 := by
    intro d
    induction d with
    | zero =>
      intro D
      obtain ⟨c, hc⟩ := exists_crossingNumber D
      have h1 := crossing_number_from_18 n c hn hc
      have h2 := hc.2 D
      show 1 * (6 * 5) * ((n - 1) * (n - 2) / 6) ≤ 10 * crossings D + 0 * (6 * 5) * 0
      omega
    | succ d ih => intro D; exact averaging (by omega) ih D
  intro d D
  have := key d D
  rw [Nat.one_mul, Nat.mul_zero] at this; exact this
end BookCrossing.K6
