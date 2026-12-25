import BookCrossing.K7.Data1
import BookCrossing.Check.Side
/-! Kernel check for the certificate without types from the orbit: gaps 3 and 4. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem k1_34 : C1.checkO O7 3 4 = true := by decide +kernel
end BookCrossing.K7
