import BookCrossing.K6.Data
/-! The inequality for all pairs of types. -/
namespace BookCrossing.K6
open BookCrossing.Cyclic
set_option Elab.async false
theorem k0 : C6.Checks 0 := by unfold CC.Checks; decide +kernel
theorem k1 : C6.Checks 1 := by unfold CC.Checks; decide +kernel
theorem k2 : C6.Checks 2 := by unfold CC.Checks; decide +kernel
theorem k3 : C6.Checks 3 := by unfold CC.Checks; decide +kernel
theorem pairs (d : Nat) (h : 2 * d ≤ 6) : C6.Checks d := by
  match d, h with
  | 0, _ => exact k0
  | 1, _ => exact k1
  | 2, _ => exact k2
  | 3, _ => exact k3
end BookCrossing.K6
