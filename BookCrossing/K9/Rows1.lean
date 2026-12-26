import BookCrossing.K9.Data
/-! Slack in the rows of the type with index `a1`. -/
namespace BookCrossing.K9
open BookCrossing.Cyclic
set_option Elab.async false
theorem r1_0 : C9.near S a1 L1.F 0 = true := by decide +kernel
theorem r1_1 : C9.near S a1 L1.F 1 = true := by decide +kernel
theorem r1_2 : C9.near S a1 L1.F 2 = true := by decide +kernel
theorem r1_3 : C9.near S a1 L1.F 3 = true := by decide +kernel
theorem r1_4 : C9.near S a1 L1.F 4 = true := by decide +kernel
theorem r1_5 : C9.near S a1 L1.F 5 = true := by decide +kernel
theorem r1_6 : C9.near S a1 L1.F 6 = true := by decide +kernel
theorem r1_7 : C9.near S a1 L1.F 7 = true := by decide +kernel
theorem r1_8 : C9.near S a1 L1.F 8 = true := by decide +kernel
theorem r1_9 : C9.near S a1 L1.F 9 = true := by decide +kernel
theorem near1 (d : Nat) (h : d ≤ 9) : C9.near S a1 L1.F d = true := by
  match d, h with
  | 0, _ => exact r1_0
  | 1, _ => exact r1_1
  | 2, _ => exact r1_2
  | 3, _ => exact r1_3
  | 4, _ => exact r1_4
  | 5, _ => exact r1_5
  | 6, _ => exact r1_6
  | 7, _ => exact r1_7
  | 8, _ => exact r1_8
  | 9, _ => exact r1_9
end BookCrossing.K9
