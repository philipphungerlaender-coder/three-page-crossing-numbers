import BookCrossing.K7.Data1
import BookCrossing.Check.Side
/-! Kernel check for the certificate without types from the orbit: gaps 1 and 5. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem k1_15 : C1.checkO O7 1 5 = true := by decide +kernel
end BookCrossing.K7
