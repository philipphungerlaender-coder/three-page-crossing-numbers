import BookCrossing.K7.Data1
import BookCrossing.Check.Side
/-! Kernel check for the certificate without types from the orbit: gaps 2 and 2. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem k1_22 : C1.checkO O7 2 2 = true := by decide +kernel
end BookCrossing.K7
