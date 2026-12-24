import BookCrossing.K7.Data
/-! Kernel check for `m = 7`: gaps 1 and 2. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem k_12 : C7.check 1 2 = true := by decide +kernel
end BookCrossing.K7
