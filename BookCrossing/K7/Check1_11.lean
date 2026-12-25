import BookCrossing.K7.Data1
import BookCrossing.Check.Side
/-! Kernel check for the certificate without types from the orbit: gaps 1 and 1. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem k1_11 : C1.checkO O7 1 1 = true := by decide +kernel
end BookCrossing.K7
