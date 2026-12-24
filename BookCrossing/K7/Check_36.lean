import BookCrossing.K7.Data
/-! Kernel check for `m = 7`: gaps 3 and 6. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem k_36 : C7.check 3 6 = true := by decide +kernel
end BookCrossing.K7
