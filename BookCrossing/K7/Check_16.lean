import BookCrossing.K7.Data
/-! Kernel check for `m = 7`: gaps 1 and 6. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem k_16 : C7.check 1 6 = true := by decide +kernel
end BookCrossing.K7
