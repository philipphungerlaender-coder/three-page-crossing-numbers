import BookCrossing.Stable.Local
/-! Kernel checks for the local inequality (all sections, orders and pages, 65124 cases in two files). -/
namespace BookCrossing.Stable
-- one after the other, because of the memory
set_option Elab.async false
theorem loc_40 : okAll 4 0 = true := by decide +kernel
theorem loc_42 : okAll 4 2 = true := by decide +kernel
theorem loc_44 : okAll 4 4 = true := by decide +kernel
theorem loc_46 : okAll 4 6 = true := by decide +kernel
theorem loc_60 : okAll 6 0 = true := by decide +kernel
theorem loc_62 : okAll 6 2 = true := by decide +kernel
theorem loc_64 : okAll 6 4 = true := by decide +kernel
theorem loc_66 : okAll 6 6 = true := by decide +kernel
end BookCrossing.Stable
