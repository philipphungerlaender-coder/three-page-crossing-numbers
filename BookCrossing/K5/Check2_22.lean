import BookCrossing.K5.Data2
/-! Kernel check for the certificate with the type 0|00112: gaps 2 and 2. -/
namespace BookCrossing.K5
open BookCrossing.Check
theorem k2_22 : C2.checkS S2 2 2 = true := by decide +kernel
end BookCrossing.K5
