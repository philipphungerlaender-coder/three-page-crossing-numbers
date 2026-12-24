import BookCrossing.K6.Data
/-! Kernel check for `m = 6`: gaps 0 and 0. -/
namespace BookCrossing.K6
open BookCrossing.Check
theorem cap : C6.cap 0 = true := by decide +kernel
theorem k_00 : C6.check 0 0 = true := by decide +kernel
end BookCrossing.K6
