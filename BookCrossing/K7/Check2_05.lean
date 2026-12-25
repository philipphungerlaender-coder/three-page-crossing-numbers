import BookCrossing.K7.Data2
/-! Kernel check for the certificate with the type 2|2001112: gaps 0 and 5. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem k2_05 : C2.checkW S2 0 5 = true := by decide +kernel
end BookCrossing.K7
