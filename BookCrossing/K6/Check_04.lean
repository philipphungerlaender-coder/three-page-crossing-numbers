import BookCrossing.K6.Data
/-! Kernel check for `m = 6`: gaps 0 and 4. -/
namespace BookCrossing.K6
open BookCrossing.Check
theorem k_04 : C6.check 0 4 = true := by decide +kernel
end BookCrossing.K6
