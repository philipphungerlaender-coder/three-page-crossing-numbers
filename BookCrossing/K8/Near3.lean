import BookCrossing.K8.Data
import BookCrossing.K8.Short
import BookCrossing.Cyclic.WNear
/-! All types that have slack 0 with an optimal type are in the short list, part 3. -/
namespace BookCrossing.K8
open BookCrossing.Cyclic
set_option Elab.async false
theorem n6_0 : Q8.near 5371 3 F 0 = true := by decide +kernel
theorem n6_1 : Q8.near 5371 3 F 1 = true := by decide +kernel
theorem n6_2 : Q8.near 5371 3 F 2 = true := by decide +kernel
theorem n6_3 : Q8.near 5371 3 F 3 = true := by decide +kernel
theorem n6_4 : Q8.near 5371 3 F 4 = true := by decide +kernel
theorem n6_5 : Q8.near 5371 3 F 5 = true := by decide +kernel
theorem n6_6 : Q8.near 5371 3 F 6 = true := by decide +kernel
theorem n6_7 : Q8.near 5371 3 F 7 = true := by decide +kernel
theorem n6_8 : Q8.near 5371 3 F 8 = true := by decide +kernel
theorem near6 (d : Nat) (h : d ≤ 8) : Q8.near 5371 3 F d = true := by
  match d, h with
  | 0, _ => exact n6_0
  | 1, _ => exact n6_1
  | 2, _ => exact n6_2
  | 3, _ => exact n6_3
  | 4, _ => exact n6_4
  | 5, _ => exact n6_5
  | 6, _ => exact n6_6
  | 7, _ => exact n6_7
  | 8, _ => exact n6_8
theorem n7_0 : Q8.near 998 3 F 0 = true := by decide +kernel
theorem n7_1 : Q8.near 998 3 F 1 = true := by decide +kernel
theorem n7_2 : Q8.near 998 3 F 2 = true := by decide +kernel
theorem n7_3 : Q8.near 998 3 F 3 = true := by decide +kernel
theorem n7_4 : Q8.near 998 3 F 4 = true := by decide +kernel
theorem n7_5 : Q8.near 998 3 F 5 = true := by decide +kernel
theorem n7_6 : Q8.near 998 3 F 6 = true := by decide +kernel
theorem n7_7 : Q8.near 998 3 F 7 = true := by decide +kernel
theorem n7_8 : Q8.near 998 3 F 8 = true := by decide +kernel
theorem near7 (d : Nat) (h : d ≤ 8) : Q8.near 998 3 F d = true := by
  match d, h with
  | 0, _ => exact n7_0
  | 1, _ => exact n7_1
  | 2, _ => exact n7_2
  | 3, _ => exact n7_3
  | 4, _ => exact n7_4
  | 5, _ => exact n7_5
  | 6, _ => exact n7_6
  | 7, _ => exact n7_7
  | 8, _ => exact n7_8
theorem n8_0 : Q8.near 3185 3 F 0 = true := by decide +kernel
theorem n8_1 : Q8.near 3185 3 F 1 = true := by decide +kernel
theorem n8_2 : Q8.near 3185 3 F 2 = true := by decide +kernel
theorem n8_3 : Q8.near 3185 3 F 3 = true := by decide +kernel
theorem n8_4 : Q8.near 3185 3 F 4 = true := by decide +kernel
theorem n8_5 : Q8.near 3185 3 F 5 = true := by decide +kernel
theorem n8_6 : Q8.near 3185 3 F 6 = true := by decide +kernel
theorem n8_7 : Q8.near 3185 3 F 7 = true := by decide +kernel
theorem n8_8 : Q8.near 3185 3 F 8 = true := by decide +kernel
theorem near8 (d : Nat) (h : d ≤ 8) : Q8.near 3185 3 F d = true := by
  match d, h with
  | 0, _ => exact n8_0
  | 1, _ => exact n8_1
  | 2, _ => exact n8_2
  | 3, _ => exact n8_3
  | 4, _ => exact n8_4
  | 5, _ => exact n8_5
  | 6, _ => exact n8_6
  | 7, _ => exact n8_7
  | 8, _ => exact n8_8
end BookCrossing.K8
