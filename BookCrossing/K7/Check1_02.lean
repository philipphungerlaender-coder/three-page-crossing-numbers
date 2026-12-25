import BookCrossing.K7.Data1
import BookCrossing.Check.Side
/-! Kernel check for the certificate without types from the orbit: gaps 0 and 2. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem k1_02 : C1.checkO O7 0 2 = true := by decide +kernel
end BookCrossing.K7
