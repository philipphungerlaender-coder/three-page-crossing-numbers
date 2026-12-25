import BookCrossing.K7.Data1
import BookCrossing.Check.Side
/-! Kernel check for the certificate without types from the orbit: gaps 0 and 1. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem k1_01 : C1.checkO O7 0 1 = true := by decide +kernel
end BookCrossing.K7
