import BookCrossing.Sharp.Local
/-! Kernel checks for the local inequality with additional terms (all sections, orders and pages, 65124 cases in two files). -/
namespace BookCrossing.Stable
-- one after the other, because of the memory
set_option Elab.async false
theorem locN_40 : okN 4 0 = true := by decide +kernel
theorem locN_42 : okN 4 2 = true := by decide +kernel
theorem locN_44 : okN 4 4 = true := by decide +kernel
theorem locN_46 : okN 4 6 = true := by decide +kernel
theorem locN_60 : okN 6 0 = true := by decide +kernel
theorem locN_62 : okN 6 2 = true := by decide +kernel
theorem locN_64 : okN 6 4 = true := by decide +kernel
theorem locN_66 : okN 6 6 = true := by decide +kernel
end BookCrossing.Stable
