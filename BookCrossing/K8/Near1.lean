import BookCrossing.K8.Data
import BookCrossing.K8.Short
import BookCrossing.Cyclic.WNear
/-! All types that have slack 0 with an optimal type are in the short list, part 1. -/
namespace BookCrossing.K8
open BookCrossing.Cyclic
set_option Elab.async false
theorem n0_0 : Q8.near 6183 0 F 0 = true := by decide +kernel
theorem n0_1 : Q8.near 6183 0 F 1 = true := by decide +kernel
theorem n0_2 : Q8.near 6183 0 F 2 = true := by decide +kernel
theorem n0_3 : Q8.near 6183 0 F 3 = true := by decide +kernel
theorem n0_4 : Q8.near 6183 0 F 4 = true := by decide +kernel
theorem n0_5 : Q8.near 6183 0 F 5 = true := by decide +kernel
theorem n0_6 : Q8.near 6183 0 F 6 = true := by decide +kernel
theorem n0_7 : Q8.near 6183 0 F 7 = true := by decide +kernel
theorem n0_8 : Q8.near 6183 0 F 8 = true := by decide +kernel
theorem near0 (d : Nat) (h : d ≤ 8) : Q8.near 6183 0 F d = true := by
  match d, h with
  | 0, _ => exact n0_0
  | 1, _ => exact n0_1
  | 2, _ => exact n0_2
  | 3, _ => exact n0_3
  | 4, _ => exact n0_4
  | 5, _ => exact n0_5
  | 6, _ => exact n0_6
  | 7, _ => exact n0_7
  | 8, _ => exact n0_8
theorem n1_0 : Q8.near 1811 0 F 0 = true := by decide +kernel
theorem n1_1 : Q8.near 1811 0 F 1 = true := by decide +kernel
theorem n1_2 : Q8.near 1811 0 F 2 = true := by decide +kernel
theorem n1_3 : Q8.near 1811 0 F 3 = true := by decide +kernel
theorem n1_4 : Q8.near 1811 0 F 4 = true := by decide +kernel
theorem n1_5 : Q8.near 1811 0 F 5 = true := by decide +kernel
theorem n1_6 : Q8.near 1811 0 F 6 = true := by decide +kernel
theorem n1_7 : Q8.near 1811 0 F 7 = true := by decide +kernel
theorem n1_8 : Q8.near 1811 0 F 8 = true := by decide +kernel
theorem near1 (d : Nat) (h : d ≤ 8) : Q8.near 1811 0 F d = true := by
  match d, h with
  | 0, _ => exact n1_0
  | 1, _ => exact n1_1
  | 2, _ => exact n1_2
  | 3, _ => exact n1_3
  | 4, _ => exact n1_4
  | 5, _ => exact n1_5
  | 6, _ => exact n1_6
  | 7, _ => exact n1_7
  | 8, _ => exact n1_8
theorem n2_0 : Q8.near 6185 0 F 0 = true := by decide +kernel
theorem n2_1 : Q8.near 6185 0 F 1 = true := by decide +kernel
theorem n2_2 : Q8.near 6185 0 F 2 = true := by decide +kernel
theorem n2_3 : Q8.near 6185 0 F 3 = true := by decide +kernel
theorem n2_4 : Q8.near 6185 0 F 4 = true := by decide +kernel
theorem n2_5 : Q8.near 6185 0 F 5 = true := by decide +kernel
theorem n2_6 : Q8.near 6185 0 F 6 = true := by decide +kernel
theorem n2_7 : Q8.near 6185 0 F 7 = true := by decide +kernel
theorem n2_8 : Q8.near 6185 0 F 8 = true := by decide +kernel
theorem near2 (d : Nat) (h : d ≤ 8) : Q8.near 6185 0 F d = true := by
  match d, h with
  | 0, _ => exact n2_0
  | 1, _ => exact n2_1
  | 2, _ => exact n2_2
  | 3, _ => exact n2_3
  | 4, _ => exact n2_4
  | 5, _ => exact n2_5
  | 6, _ => exact n2_6
  | 7, _ => exact n2_7
  | 8, _ => exact n2_8
end BookCrossing.K8
