import BookCrossing.K7.Data
/-! Kernel check for `m = 7`: gaps 3 and 3. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem k_33 : C7.check 3 3 = true := by decide +kernel
end BookCrossing.K7
