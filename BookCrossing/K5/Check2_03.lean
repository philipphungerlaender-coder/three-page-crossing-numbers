import BookCrossing.K5.Data2
/-! Kernel check for the certificate with the type 0|00112: gaps 0 and 3. -/
namespace BookCrossing.K5
open BookCrossing.Check
theorem k2_03 : C2.checkS S2 0 3 = true := by decide +kernel
end BookCrossing.K5
