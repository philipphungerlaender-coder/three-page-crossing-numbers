import BookCrossing.K6.Data
/-! Kernel check for `m = 6`: gaps 3 and 3. -/
namespace BookCrossing.K6
open BookCrossing.Check
theorem k_33 : C6.check 3 3 = true := by decide +kernel
end BookCrossing.K6
