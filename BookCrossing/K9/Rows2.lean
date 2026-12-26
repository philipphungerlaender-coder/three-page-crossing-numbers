import BookCrossing.K9.Data
/-! Slack in the rows of the type with index `a2`. -/
namespace BookCrossing.K9
open BookCrossing.Cyclic
set_option Elab.async false
theorem r2_0 : C9.near S a2 L2.F 0 = true := by decide +kernel
theorem r2_1 : C9.near S a2 L2.F 1 = true := by decide +kernel
theorem r2_2 : C9.near S a2 L2.F 2 = true := by decide +kernel
theorem r2_3 : C9.near S a2 L2.F 3 = true := by decide +kernel
theorem r2_4 : C9.near S a2 L2.F 4 = true := by decide +kernel
theorem r2_5 : C9.near S a2 L2.F 5 = true := by decide +kernel
theorem r2_6 : C9.near S a2 L2.F 6 = true := by decide +kernel
theorem r2_7 : C9.near S a2 L2.F 7 = true := by decide +kernel
theorem r2_8 : C9.near S a2 L2.F 8 = true := by decide +kernel
theorem r2_9 : C9.near S a2 L2.F 9 = true := by decide +kernel
theorem near2 (d : Nat) (h : d ≤ 9) : C9.near S a2 L2.F d = true := by
  match d, h with
  | 0, _ => exact r2_0
  | 1, _ => exact r2_1
  | 2, _ => exact r2_2
  | 3, _ => exact r2_3
  | 4, _ => exact r2_4
  | 5, _ => exact r2_5
  | 6, _ => exact r2_6
  | 7, _ => exact r2_7
  | 8, _ => exact r2_8
  | 9, _ => exact r2_9
end BookCrossing.K9
