import BookCrossing.Full.Local
/-! Kernel checks for the local inequality (all sections, orders and pages, 65124 cases in two files). -/
namespace BookCrossing.Stable
-- one after the other, because of the memory
set_option Elab.async false
theorem locX_40 : okX 4 0 = true := by decide +kernel
theorem locX_42 : okX 4 2 = true := by decide +kernel
theorem locX_44 : okX 4 4 = true := by decide +kernel
theorem locX_46 : okX 4 6 = true := by decide +kernel
theorem locX_60 : okX 6 0 = true := by decide +kernel
theorem locX_62 : okX 6 2 = true := by decide +kernel
theorem locX_64 : okX 6 4 = true := by decide +kernel
theorem locX_66 : okX 6 6 = true := by decide +kernel
end BookCrossing.Stable
