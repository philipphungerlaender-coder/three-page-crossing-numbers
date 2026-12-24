import BookCrossing.K7.Data
/-! Kernel check for `m = 7`: gaps 0 and 4. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem k_04 : C7.check 0 4 = true := by decide +kernel
end BookCrossing.K7
