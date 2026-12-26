import BookCrossing.K9.Data
import BookCrossing.Cyclic.Both
/-! Types in the same gap: the inequality for pairs and the inequality for the diagonal. -/
namespace BookCrossing.K9
-- one after the other, because every evaluation needs up to 2 GB of memory
set_option Elab.async false
theorem k_0_000_0 : C9.checkQ K al 9 0 0 0 0 = true := by decide +kernel
theorem k_0_000_1 : C9.checkQ K al 9 0 0 0 1 = true := by decide +kernel
theorem k_0_000_2 : C9.checkQ K al 9 0 0 0 2 = true := by decide +kernel
theorem k_0_000 : C9.check 0 0 0 0 = true := (C9.both_of (by decide) k_0_000_0 k_0_000_1 k_0_000_2).1
theorem d_000 : C9.dCheckP K al 9 0 0 0 = true := (C9.both_of (by decide) k_0_000_0 k_0_000_1 k_0_000_2).2
end BookCrossing.K9
