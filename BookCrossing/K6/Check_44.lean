import BookCrossing.K6.Data
/-! Kernel check for `m = 6`: gaps 4 and 4. -/
namespace BookCrossing.K6
open BookCrossing.Check
theorem k_44 : C6.check 4 4 = true := by decide +kernel
end BookCrossing.K6
