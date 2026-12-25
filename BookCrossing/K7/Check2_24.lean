import BookCrossing.K7.Data2
/-! Kernel check for the certificate with the type 2|2001112: gaps 2 and 4. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem k2_24 : C2.checkW S2 2 4 = true := by decide +kernel
end BookCrossing.K7
