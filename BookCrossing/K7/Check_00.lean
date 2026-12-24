import BookCrossing.K7.Data
/-! Kernel check for `m = 7`: gaps 0 and 0. -/
namespace BookCrossing.K7
open BookCrossing.Check
theorem cap : C7.cap 0 = true := by decide +kernel
theorem k_00 : C7.check 0 0 = true := by decide +kernel
end BookCrossing.K7
