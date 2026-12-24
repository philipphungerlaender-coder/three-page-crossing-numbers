import BookCrossing.K7.Data
/-! Kernel check for `m = 7`: gaps 2 and 3. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem k_23 : C7.check 2 3 = true := by decide +kernel
end BookCrossing.K7
