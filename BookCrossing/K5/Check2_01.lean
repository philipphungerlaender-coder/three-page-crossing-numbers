import BookCrossing.K5.Data2
/-! Kernel check for the certificate with the type 0|00112: gaps 0 and 1. -/
namespace BookCrossing.K5
open BookCrossing.Check
theorem k2_01 : C2.checkS S2 0 1 = true := by decide +kernel
end BookCrossing.K5
