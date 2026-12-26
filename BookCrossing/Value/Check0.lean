import BookCrossing.Value.Local
/-! Kernel checks for the sharper local inequality (all sections, orders and pages, 65124 cases in two files). -/
namespace BookCrossing.Stable
-- one after the other, because of the memory
set_option Elab.async false
theorem loc2_00 : okAll2 0 0 = true := by decide +kernel
theorem loc2_02 : okAll2 0 2 = true := by decide +kernel
theorem loc2_04 : okAll2 0 4 = true := by decide +kernel
theorem loc2_06 : okAll2 0 6 = true := by decide +kernel
theorem loc2_20 : okAll2 2 0 = true := by decide +kernel
theorem loc2_22 : okAll2 2 2 = true := by decide +kernel
theorem loc2_24 : okAll2 2 4 = true := by decide +kernel
theorem loc2_26 : okAll2 2 6 = true := by decide +kernel
end BookCrossing.Stable
