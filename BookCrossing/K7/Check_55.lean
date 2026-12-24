import BookCrossing.K7.Data
/-! Kernel check for `m = 7`: gaps 5 and 5. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem k_55 : C7.check 5 5 = true := by decide +kernel
end BookCrossing.K7
