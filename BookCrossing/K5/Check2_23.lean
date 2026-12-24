import BookCrossing.K5.Data2
/-! Kernel check for the certificate with the type 0|00112: gaps 2 and 3. -/
namespace BookCrossing.K5
open BookCrossing.Check
theorem k2_23 : C2.checkS S2 2 3 = true := by decide +kernel
end BookCrossing.K5
