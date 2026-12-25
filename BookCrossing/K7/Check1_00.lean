import BookCrossing.K7.Data1
import BookCrossing.Check.Side
/-! Kernel check for the certificate without types from the orbit: gaps 0 and 0. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem cap1 : C1.cap 0 = true := by decide +kernel
theorem k1_00 : C1.checkO O7 0 0 = true := by decide +kernel
end BookCrossing.K7
