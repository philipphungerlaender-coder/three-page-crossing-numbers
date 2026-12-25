import BookCrossing.K7.Data1
import BookCrossing.Check.Side
/-! Kernel check for the certificate without types from the orbit: gaps 6 and 6. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem k1_66 : C1.checkO O7 6 6 = true := by decide +kernel
end BookCrossing.K7
