import BookCrossing.K6.Data
/-! Slack in the rows of the two optimal types. -/
namespace BookCrossing.K6
open BookCrossing.Cyclic
set_option Elab.async false
theorem near1 : ∀ d, d < 7 → C6.near S a1 L1.F d = true := by decide +kernel
theorem near2 : ∀ d, d < 7 → C6.near S a2 L2.F d = true := by decide +kernel
end BookCrossing.K6
