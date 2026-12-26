import BookCrossing.Stable.Local
/-! Kernel checks for the local inequality (all sections, orders and pages, 65124 cases in two files). -/
namespace BookCrossing.Stable
-- one after the other, because of the memory
set_option Elab.async false
theorem loc_00 : okAll 0 0 = true := by decide +kernel
theorem loc_02 : okAll 0 2 = true := by decide +kernel
theorem loc_04 : okAll 0 4 = true := by decide +kernel
theorem loc_06 : okAll 0 6 = true := by decide +kernel
theorem loc_20 : okAll 2 0 = true := by decide +kernel
theorem loc_22 : okAll 2 2 = true := by decide +kernel
theorem loc_24 : okAll 2 4 = true := by decide +kernel
theorem loc_26 : okAll 2 6 = true := by decide +kernel
end BookCrossing.Stable
