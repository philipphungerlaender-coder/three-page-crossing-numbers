import BookCrossing.K7.Data2
/-! Kernel check for the certificate with the type 2|2001112: gaps 4 and 6. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem k2_46 : C2.checkW S2 4 6 = true := by decide +kernel
end BookCrossing.K7
