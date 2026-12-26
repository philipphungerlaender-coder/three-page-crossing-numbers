import BookCrossing.K8.Data
import BookCrossing.K8.Short
import BookCrossing.Cyclic.WNear
/-! All types that have slack 0 with an optimal type are in the short list, part 2. -/
namespace BookCrossing.K8
open BookCrossing.Cyclic
set_option Elab.async false
theorem n3_0 : Q8.near 3183 3 F 0 = true := by decide +kernel
theorem n3_1 : Q8.near 3183 3 F 1 = true := by decide +kernel
theorem n3_2 : Q8.near 3183 3 F 2 = true := by decide +kernel
theorem n3_3 : Q8.near 3183 3 F 3 = true := by decide +kernel
theorem n3_4 : Q8.near 3183 3 F 4 = true := by decide +kernel
theorem n3_5 : Q8.near 3183 3 F 5 = true := by decide +kernel
theorem n3_6 : Q8.near 3183 3 F 6 = true := by decide +kernel
theorem n3_7 : Q8.near 3183 3 F 7 = true := by decide +kernel
theorem n3_8 : Q8.near 3183 3 F 8 = true := by decide +kernel
theorem near3 (d : Nat) (h : d ≤ 8) : Q8.near 3183 3 F d = true := by
  match d, h with
  | 0, _ => exact n3_0
  | 1, _ => exact n3_1
  | 2, _ => exact n3_2
  | 3, _ => exact n3_3
  | 4, _ => exact n3_4
  | 5, _ => exact n3_5
  | 6, _ => exact n3_6
  | 7, _ => exact n3_7
  | 8, _ => exact n3_8
theorem n4_0 : Q8.near 5370 3 F 0 = true := by decide +kernel
theorem n4_1 : Q8.near 5370 3 F 1 = true := by decide +kernel
theorem n4_2 : Q8.near 5370 3 F 2 = true := by decide +kernel
theorem n4_3 : Q8.near 5370 3 F 3 = true := by decide +kernel
theorem n4_4 : Q8.near 5370 3 F 4 = true := by decide +kernel
theorem n4_5 : Q8.near 5370 3 F 5 = true := by decide +kernel
theorem n4_6 : Q8.near 5370 3 F 6 = true := by decide +kernel
theorem n4_7 : Q8.near 5370 3 F 7 = true := by decide +kernel
theorem n4_8 : Q8.near 5370 3 F 8 = true := by decide +kernel
theorem near4 (d : Nat) (h : d ≤ 8) : Q8.near 5370 3 F d = true := by
  match d, h with
  | 0, _ => exact n4_0
  | 1, _ => exact n4_1
  | 2, _ => exact n4_2
  | 3, _ => exact n4_3
  | 4, _ => exact n4_4
  | 5, _ => exact n4_5
  | 6, _ => exact n4_6
  | 7, _ => exact n4_7
  | 8, _ => exact n4_8
theorem n5_0 : Q8.near 997 3 F 0 = true := by decide +kernel
theorem n5_1 : Q8.near 997 3 F 1 = true := by decide +kernel
theorem n5_2 : Q8.near 997 3 F 2 = true := by decide +kernel
theorem n5_3 : Q8.near 997 3 F 3 = true := by decide +kernel
theorem n5_4 : Q8.near 997 3 F 4 = true := by decide +kernel
theorem n5_5 : Q8.near 997 3 F 5 = true := by decide +kernel
theorem n5_6 : Q8.near 997 3 F 6 = true := by decide +kernel
theorem n5_7 : Q8.near 997 3 F 7 = true := by decide +kernel
theorem n5_8 : Q8.near 997 3 F 8 = true := by decide +kernel
theorem near5 (d : Nat) (h : d ≤ 8) : Q8.near 997 3 F d = true := by
  match d, h with
  | 0, _ => exact n5_0
  | 1, _ => exact n5_1
  | 2, _ => exact n5_2
  | 3, _ => exact n5_3
  | 4, _ => exact n5_4
  | 5, _ => exact n5_5
  | 6, _ => exact n5_6
  | 7, _ => exact n5_7
  | 8, _ => exact n5_8
end BookCrossing.K8
