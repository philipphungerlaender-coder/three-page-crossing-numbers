import BookCrossing.K5.Data2
/-! Kernel check for the certificate with the type 0|00112: gaps 3 and 3. -/
namespace BookCrossing.K5
open BookCrossing.Check
theorem k2_33 : C2.checkS S2 3 3 = true := by decide +kernel
end BookCrossing.K5
