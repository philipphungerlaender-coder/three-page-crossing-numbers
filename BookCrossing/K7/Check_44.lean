import BookCrossing.K7.Data
/-! Kernel check for `m = 7`: gaps 4 and 4. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem k_44 : C7.check 4 4 = true := by decide +kernel
end BookCrossing.K7
