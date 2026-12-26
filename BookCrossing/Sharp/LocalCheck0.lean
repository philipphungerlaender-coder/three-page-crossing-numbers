import BookCrossing.Sharp.Local
/-! Kernel checks for the local inequality with additional terms (all sections, orders and pages, 65124 cases in two files). -/
namespace BookCrossing.Stable
-- one after the other, because of the memory
set_option Elab.async false
theorem locN_00 : okN 0 0 = true := by decide +kernel
theorem locN_02 : okN 0 2 = true := by decide +kernel
theorem locN_04 : okN 0 4 = true := by decide +kernel
theorem locN_06 : okN 0 6 = true := by decide +kernel
theorem locN_20 : okN 2 0 = true := by decide +kernel
theorem locN_22 : okN 2 2 = true := by decide +kernel
theorem locN_24 : okN 2 4 = true := by decide +kernel
theorem locN_26 : okN 2 6 = true := by decide +kernel
end BookCrossing.Stable
