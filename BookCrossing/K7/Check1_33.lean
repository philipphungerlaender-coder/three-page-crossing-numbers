import BookCrossing.K7.Data1
import BookCrossing.Check.Side
/-! Kernel check for the certificate without types from the orbit: gaps 3 and 3. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem k1_33 : C1.checkO O7 3 3 = true := by decide +kernel
end BookCrossing.K7
