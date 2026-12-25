import BookCrossing.K7.Data1
import BookCrossing.Check.Side
/-! Kernel check for the certificate without types from the orbit: gaps 3 and 6. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem k1_36 : C1.checkO O7 3 6 = true := by decide +kernel
end BookCrossing.K7
