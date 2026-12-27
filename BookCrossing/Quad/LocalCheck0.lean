import BookCrossing.Quad.Local
/-! Kernel checks for the inequality for two vertices of each part (all sections, orders and pages, 65124 cases in two files). -/
namespace BookCrossing.Stable
-- one after the other, because of the memory
set_option Elab.async false
theorem locQ_00 : okQ 0 0 = true := by decide +kernel
theorem locQ_02 : okQ 0 2 = true := by decide +kernel
theorem locQ_04 : okQ 0 4 = true := by decide +kernel
theorem locQ_06 : okQ 0 6 = true := by decide +kernel
theorem locQ_20 : okQ 2 0 = true := by decide +kernel
theorem locQ_22 : okQ 2 2 = true := by decide +kernel
theorem locQ_24 : okQ 2 4 = true := by decide +kernel
theorem locQ_26 : okQ 2 6 = true := by decide +kernel
end BookCrossing.Stable
