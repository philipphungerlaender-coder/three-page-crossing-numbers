import BookCrossing.K7.Main
import BookCrossing.Averaging
/-! # A lower bound for all `m ≥ 7` -/
namespace BookCrossing

/-- Every 3-page drawing of `K_{m,n}` with `m ≥ 7` has at least `m (m - 1) (1581 n² - 20622 n) / 82488` crossings; asymptotically this is the fraction `527 / 6874` of `m (m - 1) n² / 4`. -/
theorem lower_bound_general (n : Nat) : ∀ d : Nat, ∀ D : BookDrawing (d + 7) n 3,
    1581 * ((d + 7) * (d + 7 - 1)) * (n * n) ≤ 82488 * crossings D + 20622 * ((d + 7) * (d + 7 - 1)) * n
  | 0, D => by
    have h := K7.lower_bound n D
    show 1581 * (7 * 6) * (n * n) ≤ 82488 * crossings D + 20622 * (7 * 6) * n
    omega
  | d + 1, D => averaging (m := d + 7) (by omega) (lower_bound_general n d) D
end BookCrossing
