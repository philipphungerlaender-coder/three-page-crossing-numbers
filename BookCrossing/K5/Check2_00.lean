import BookCrossing.K5.Data2
/-! Kernel check for the certificate with the type 0|00112: gaps 0 and 0. -/
namespace BookCrossing.K5
open BookCrossing.Check
theorem cap2 : C2.cap S2.exMax = true := by decide +kernel
theorem k2_00 : C2.checkS S2 0 0 = true := by decide +kernel
end BookCrossing.K5
