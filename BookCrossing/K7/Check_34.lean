import BookCrossing.K7.Data
/-! Kernel check for `m = 7`: gaps 3 and 4. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem k_34 : C7.check 3 4 = true := by decide +kernel
end BookCrossing.K7
