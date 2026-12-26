import BookCrossing.Value.Local
/-! Kernel checks for the sharper local inequality (all sections, orders and pages, 65124 cases in two files). -/
namespace BookCrossing.Stable
-- one after the other, because of the memory
set_option Elab.async false
theorem loc2_40 : okAll2 4 0 = true := by decide +kernel
theorem loc2_42 : okAll2 4 2 = true := by decide +kernel
theorem loc2_44 : okAll2 4 4 = true := by decide +kernel
theorem loc2_46 : okAll2 4 6 = true := by decide +kernel
theorem loc2_60 : okAll2 6 0 = true := by decide +kernel
theorem loc2_62 : okAll2 6 2 = true := by decide +kernel
theorem loc2_64 : okAll2 6 4 = true := by decide +kernel
theorem loc2_66 : okAll2 6 6 = true := by decide +kernel
end BookCrossing.Stable
