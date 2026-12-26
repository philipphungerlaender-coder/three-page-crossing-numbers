import BookCrossing.Full.Local
/-! Kernel checks for the local inequality (all sections, orders and pages, 65124 cases in two files). -/
namespace BookCrossing.Stable
-- one after the other, because of the memory
set_option Elab.async false
theorem locX_00 : okX 0 0 = true := by decide +kernel
theorem locX_02 : okX 0 2 = true := by decide +kernel
theorem locX_04 : okX 0 4 = true := by decide +kernel
theorem locX_06 : okX 0 6 = true := by decide +kernel
theorem locX_20 : okX 2 0 = true := by decide +kernel
theorem locX_22 : okX 2 2 = true := by decide +kernel
theorem locX_24 : okX 2 4 = true := by decide +kernel
theorem locX_26 : okX 2 6 = true := by decide +kernel
end BookCrossing.Stable
