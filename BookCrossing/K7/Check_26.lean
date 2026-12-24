import BookCrossing.K7.Data
/-! Kernel check for `m = 7`: gaps 2 and 6. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem k_26 : C7.check 2 6 = true := by decide +kernel
end BookCrossing.K7
