import BookCrossing.K7.Data2
/-! Kernel check for the certificate with the type 2|2001112: gaps 0 and 1. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem k2_01 : C2.checkW S2 0 1 = true := by decide +kernel
end BookCrossing.K7
