import BookCrossing.K6.Data
/-! Kernel check for `m = 6`: gaps 2 and 4. -/
namespace BookCrossing.K6
open BookCrossing.Check
theorem k_24 : C6.check 2 4 = true := by decide +kernel
end BookCrossing.K6
