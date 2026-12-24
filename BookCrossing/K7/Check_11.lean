import BookCrossing.K7.Data
/-! Kernel check for `m = 7`: gaps 1 and 1. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem k_11 : C7.check 1 1 = true := by decide +kernel
end BookCrossing.K7
