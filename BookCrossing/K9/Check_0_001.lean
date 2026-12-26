import BookCrossing.K9.Data
import BookCrossing.Cyclic.Both
/-! Types in the same gap: the inequality for pairs and the inequality for the diagonal. -/
namespace BookCrossing.K9
-- one after the other, because every evaluation needs up to 2 GB of memory
set_option Elab.async false
theorem k_0_001_0 : C9.checkQ K al 9 0 0 1 0 = true := by decide +kernel
theorem k_0_001_1 : C9.checkQ K al 9 0 0 1 1 = true := by decide +kernel
theorem k_0_001_2 : C9.checkQ K al 9 0 0 1 2 = true := by decide +kernel
theorem k_0_001 : C9.check 0 0 0 1 = true := (C9.both_of (by decide) k_0_001_0 k_0_001_1 k_0_001_2).1
theorem d_001 : C9.dCheckP K al 9 0 0 1 = true := (C9.both_of (by decide) k_0_001_0 k_0_001_1 k_0_001_2).2
end BookCrossing.K9
