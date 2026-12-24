import BookCrossing.K5.Data1
import BookCrossing.Check.Side
/-! Kernel checks for the certificate without types from the orbit. -/
namespace BookCrossing.K5
open BookCrossing.Check
theorem cap1 : C1.cap 0 = true := by decide +kernel
theorem k1_00 : C1.checkO O5 0 0 = true := by decide +kernel
theorem k1_01 : C1.checkO O5 0 1 = true := by decide +kernel
theorem k1_02 : C1.checkO O5 0 2 = true := by decide +kernel
theorem k1_03 : C1.checkO O5 0 3 = true := by decide +kernel
theorem k1_04 : C1.checkO O5 0 4 = true := by decide +kernel
theorem k1_11 : C1.checkO O5 1 1 = true := by decide +kernel
theorem k1_12 : C1.checkO O5 1 2 = true := by decide +kernel
theorem k1_13 : C1.checkO O5 1 3 = true := by decide +kernel
theorem k1_14 : C1.checkO O5 1 4 = true := by decide +kernel
theorem k1_22 : C1.checkO O5 2 2 = true := by decide +kernel
theorem k1_23 : C1.checkO O5 2 3 = true := by decide +kernel
theorem k1_24 : C1.checkO O5 2 4 = true := by decide +kernel
theorem k1_33 : C1.checkO O5 3 3 = true := by decide +kernel
theorem k1_34 : C1.checkO O5 3 4 = true := by decide +kernel
theorem k1_44 : C1.checkO O5 4 4 = true := by decide +kernel
end BookCrossing.K5
