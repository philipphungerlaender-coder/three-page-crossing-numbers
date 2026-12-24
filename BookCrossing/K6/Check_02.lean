import BookCrossing.K6.Data
/-! Kernel check for `m = 6`: gaps 0 and 2. -/
namespace BookCrossing.K6
open BookCrossing.Check
theorem k_02 : C6.check 0 2 = true := by decide +kernel
end BookCrossing.K6
