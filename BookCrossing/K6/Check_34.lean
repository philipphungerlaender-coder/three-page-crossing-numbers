import BookCrossing.K6.Data
/-! Kernel check for `m = 6`: gaps 3 and 4. -/
namespace BookCrossing.K6
open BookCrossing.Check
theorem k_34 : C6.check 3 4 = true := by decide +kernel
end BookCrossing.K6
