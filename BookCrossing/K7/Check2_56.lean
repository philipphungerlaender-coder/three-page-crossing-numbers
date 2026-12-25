import BookCrossing.K7.Data2
/-! Kernel check for the certificate with the type 2|2001112: gaps 5 and 6. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem k2_56 : C2.checkW S2 5 6 = true := by decide +kernel
end BookCrossing.K7
