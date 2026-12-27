import BookCrossing.K9.Main
import BookCrossing.Averaging
/-! # Lower bounds for all `m ≥ 9` -/
namespace BookCrossing.K9
open BookCrossing

/-- For `n ≥ 15` every 3-page drawing of `K_{m,n}` with `m = d + 9` has at least `m (m - 1) / 8 * ⌊(n - 1) (n - 2) / 6⌋` crossings. -/
theorem lower_bound_general_exact (n : Nat) (hn : 15 ≤ n) : ∀ d : Nat, ∀ D : BookDrawing (d + 9) n 3,
    (d + 9) * (d + 9 - 1) * ((n - 1) * (n - 2) / 6) ≤ 8 * crossings D := by
  have key : ∀ d : Nat, ∀ D : BookDrawing (d + 9) n 3, 1 * ((d + 9) * (d + 9 - 1)) * ((n - 1) * (n - 2) / 6) ≤ 8 * crossings D + 0 * ((d + 9) * (d + 9 - 1)) * 0 := by
    intro d
    induction d with
    | zero =>
      intro D
      have h := lower_large n hn D
      show 1 * (9 * 8) * ((n - 1) * (n - 2) / 6) ≤ 8 * crossings D + 0
      omega
    | succ d ih => intro D; exact averaging (m := d + 9) (by omega) ih D
  intro d D
  have := key d D
  rwa [Nat.one_mul] at this

/-- Every 3-page drawing of `K_{m,n}` with `m = d + 9` has at least `m (m - 1) (n² - 3 n - 6) / 48` crossings; asymptotically this is the fraction `1 / 12` of `m (m - 1) n² / 4`. -/
theorem lower_bound_general (n : Nat) : ∀ d : Nat, ∀ D : BookDrawing (d + 9) n 3,
    (d + 9) * (d + 9 - 1) * (n * n) ≤ 48 * crossings D + (d + 9) * (d + 9 - 1) * (3 * n + 6) := by
  have key : ∀ d : Nat, ∀ D : BookDrawing (d + 9) n 3, 1 * ((d + 9) * (d + 9 - 1)) * (n * n) ≤ 48 * crossings D + 1 * ((d + 9) * (d + 9 - 1)) * (3 * n + 6) := by
    intro d
    induction d with
    | zero =>
      intro D
      have h := lower n D
      show 1 * (9 * 8) * (n * n) ≤ 48 * crossings D + 1 * (9 * 8) * (3 * n + 6)
      omega
    | succ d ih => intro D; exact averaging (m := d + 9) (by omega) ih D
  intro d D
  have := key d D
  rwa [Nat.one_mul] at this
end BookCrossing.K9
