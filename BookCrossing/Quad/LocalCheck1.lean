import BookCrossing.Quad.Local
/-! Kernel checks for the inequality for two vertices of each part (all sections, orders and pages, 65124 cases in two files). -/
namespace BookCrossing.Stable
-- one after the other, because of the memory
set_option Elab.async false
theorem locQ_40 : okQ 4 0 = true := by decide +kernel
theorem locQ_42 : okQ 4 2 = true := by decide +kernel
theorem locQ_44 : okQ 4 4 = true := by decide +kernel
theorem locQ_46 : okQ 4 6 = true := by decide +kernel
theorem locQ_60 : okQ 6 0 = true := by decide +kernel
theorem locQ_62 : okQ 6 2 = true := by decide +kernel
theorem locQ_64 : okQ 6 4 = true := by decide +kernel
theorem locQ_66 : okQ 6 6 = true := by decide +kernel
end BookCrossing.Stable
