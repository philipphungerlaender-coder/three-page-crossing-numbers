import BookCrossing.K7.Data1
import BookCrossing.Check.Side
/-! Kernel check for the certificate without types from the orbit: gaps 4 and 6. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem k1_46 : C1.checkO O7 4 6 = true := by decide +kernel
end BookCrossing.K7
