import BookCrossing.Flag.Word
import BookCrossing.Flag.Reduce
/-! The inequality for the cyclic order number 1: one evaluation in the kernel for every choice of the pages of four edges. -/
namespace BookCrossing.Flag
-- one after the other, because every evaluation needs up to 1 GB of memory
set_option Elab.async false
theorem c1_000 : okV (ent (wa 1)) (ent (wb 1)) 0 0 0 = true := by decide +kernel
theorem c1_001 : okV (ent (wa 1)) (ent (wb 1)) 0 0 1 = true := by decide +kernel
theorem c1_010 : okV (ent (wa 1)) (ent (wb 1)) 0 1 0 = true := by decide +kernel
theorem c1_011 : okV (ent (wa 1)) (ent (wb 1)) 0 1 1 = true := by decide +kernel
theorem c1_012 : okV (ent (wa 1)) (ent (wb 1)) 0 1 2 = true := by decide +kernel
theorem c1_100 : okV (ent (wa 1)) (ent (wb 1)) 1 0 0 = true := by decide +kernel
theorem c1_101 : okV (ent (wa 1)) (ent (wb 1)) 1 0 1 = true := by decide +kernel
theorem c1_102 : okV (ent (wa 1)) (ent (wb 1)) 1 0 2 = true := by decide +kernel
theorem c1_110 : okV (ent (wa 1)) (ent (wb 1)) 1 1 0 = true := by decide +kernel
theorem c1_111 : okV (ent (wa 1)) (ent (wb 1)) 1 1 1 = true := by decide +kernel
theorem c1_112 : okV (ent (wa 1)) (ent (wb 1)) 1 1 2 = true := by decide +kernel
theorem c1_120 : okV (ent (wa 1)) (ent (wb 1)) 1 2 0 = true := by decide +kernel
theorem c1_121 : okV (ent (wa 1)) (ent (wb 1)) 1 2 1 = true := by decide +kernel
theorem c1_122 : okV (ent (wa 1)) (ent (wb 1)) 1 2 2 = true := by decide +kernel
end BookCrossing.Flag
