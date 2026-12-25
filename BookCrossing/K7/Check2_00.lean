import BookCrossing.K7.Data2
/-! Kernel check for the certificate with the type 2|2001112: gaps 0 and 0. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem cap2 : C2.cap S2.exMax = true := by decide +kernel
theorem k2_00 : C2.checkW S2 0 0 = true := by decide +kernel
end BookCrossing.K7
