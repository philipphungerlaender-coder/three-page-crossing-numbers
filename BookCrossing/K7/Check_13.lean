import BookCrossing.K7.Data
/-! Kernel check for `m = 7`: gaps 1 and 3. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem k_13 : C7.check 1 3 = true := by decide +kernel
end BookCrossing.K7
