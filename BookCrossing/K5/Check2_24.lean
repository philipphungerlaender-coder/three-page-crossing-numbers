import BookCrossing.K5.Data2
/-! Kernel check for the certificate with the type 0|00112: gaps 2 and 4. -/
namespace BookCrossing.K5
open BookCrossing.Check
theorem k2_24 : C2.checkS S2 2 4 = true := by decide +kernel
end BookCrossing.K5
