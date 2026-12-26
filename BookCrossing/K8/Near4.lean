import BookCrossing.K8.Data
import BookCrossing.K8.Short
import BookCrossing.Cyclic.WNear
/-! All types that have slack 0 with an optimal type are in the short list, part 4. -/
namespace BookCrossing.K8
open BookCrossing.Cyclic
set_option Elab.async false
theorem n9_0 : Q8.near 2424 6 F 0 = true := by decide +kernel
theorem n9_1 : Q8.near 2424 6 F 1 = true := by decide +kernel
theorem n9_2 : Q8.near 2424 6 F 2 = true := by decide +kernel
theorem n9_3 : Q8.near 2424 6 F 3 = true := by decide +kernel
theorem n9_4 : Q8.near 2424 6 F 4 = true := by decide +kernel
theorem n9_5 : Q8.near 2424 6 F 5 = true := by decide +kernel
theorem n9_6 : Q8.near 2424 6 F 6 = true := by decide +kernel
theorem n9_7 : Q8.near 2424 6 F 7 = true := by decide +kernel
theorem n9_8 : Q8.near 2424 6 F 8 = true := by decide +kernel
theorem near9 (d : Nat) (h : d ≤ 8) : Q8.near 2424 6 F d = true := by
  match d, h with
  | 0, _ => exact n9_0
  | 1, _ => exact n9_1
  | 2, _ => exact n9_2
  | 3, _ => exact n9_3
  | 4, _ => exact n9_4
  | 5, _ => exact n9_5
  | 6, _ => exact n9_6
  | 7, _ => exact n9_7
  | 8, _ => exact n9_8
theorem n10_0 : Q8.near 238 6 F 0 = true := by decide +kernel
theorem n10_1 : Q8.near 238 6 F 1 = true := by decide +kernel
theorem n10_2 : Q8.near 238 6 F 2 = true := by decide +kernel
theorem n10_3 : Q8.near 238 6 F 3 = true := by decide +kernel
theorem n10_4 : Q8.near 238 6 F 4 = true := by decide +kernel
theorem n10_5 : Q8.near 238 6 F 5 = true := by decide +kernel
theorem n10_6 : Q8.near 238 6 F 6 = true := by decide +kernel
theorem n10_7 : Q8.near 238 6 F 7 = true := by decide +kernel
theorem n10_8 : Q8.near 238 6 F 8 = true := by decide +kernel
theorem near10 (d : Nat) (h : d ≤ 8) : Q8.near 238 6 F d = true := by
  match d, h with
  | 0, _ => exact n10_0
  | 1, _ => exact n10_1
  | 2, _ => exact n10_2
  | 3, _ => exact n10_3
  | 4, _ => exact n10_4
  | 5, _ => exact n10_5
  | 6, _ => exact n10_6
  | 7, _ => exact n10_7
  | 8, _ => exact n10_8
theorem n11_0 : Q8.near 2425 6 F 0 = true := by decide +kernel
theorem n11_1 : Q8.near 2425 6 F 1 = true := by decide +kernel
theorem n11_2 : Q8.near 2425 6 F 2 = true := by decide +kernel
theorem n11_3 : Q8.near 2425 6 F 3 = true := by decide +kernel
theorem n11_4 : Q8.near 2425 6 F 4 = true := by decide +kernel
theorem n11_5 : Q8.near 2425 6 F 5 = true := by decide +kernel
theorem n11_6 : Q8.near 2425 6 F 6 = true := by decide +kernel
theorem n11_7 : Q8.near 2425 6 F 7 = true := by decide +kernel
theorem n11_8 : Q8.near 2425 6 F 8 = true := by decide +kernel
theorem near11 (d : Nat) (h : d ≤ 8) : Q8.near 2425 6 F d = true := by
  match d, h with
  | 0, _ => exact n11_0
  | 1, _ => exact n11_1
  | 2, _ => exact n11_2
  | 3, _ => exact n11_3
  | 4, _ => exact n11_4
  | 5, _ => exact n11_5
  | 6, _ => exact n11_6
  | 7, _ => exact n11_7
  | 8, _ => exact n11_8
end BookCrossing.K8
