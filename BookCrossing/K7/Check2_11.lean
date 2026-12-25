import BookCrossing.K7.Data2
/-! Kernel check for the certificate with the type 2|2001112: gaps 1 and 1. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem k2_11 : C2.checkW S2 1 1 = true := by decide +kernel
end BookCrossing.K7
