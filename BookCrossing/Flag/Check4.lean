import BookCrossing.Flag.Word
import BookCrossing.Flag.Reduce
/-! The inequality for the cyclic order number 4: one evaluation in the kernel for every choice of the pages of four edges. -/
namespace BookCrossing.Flag
-- one after the other, because every evaluation needs up to 1 GB of memory
set_option Elab.async false
theorem c4_000 : okV (ent (wa 4)) (ent (wb 4)) 0 0 0 = true := by decide +kernel
theorem c4_001 : okV (ent (wa 4)) (ent (wb 4)) 0 0 1 = true := by decide +kernel
theorem c4_010 : okV (ent (wa 4)) (ent (wb 4)) 0 1 0 = true := by decide +kernel
theorem c4_011 : okV (ent (wa 4)) (ent (wb 4)) 0 1 1 = true := by decide +kernel
theorem c4_012 : okV (ent (wa 4)) (ent (wb 4)) 0 1 2 = true := by decide +kernel
theorem c4_100 : okV (ent (wa 4)) (ent (wb 4)) 1 0 0 = true := by decide +kernel
theorem c4_101 : okV (ent (wa 4)) (ent (wb 4)) 1 0 1 = true := by decide +kernel
theorem c4_102 : okV (ent (wa 4)) (ent (wb 4)) 1 0 2 = true := by decide +kernel
theorem c4_110 : okV (ent (wa 4)) (ent (wb 4)) 1 1 0 = true := by decide +kernel
theorem c4_111 : okV (ent (wa 4)) (ent (wb 4)) 1 1 1 = true := by decide +kernel
theorem c4_112 : okV (ent (wa 4)) (ent (wb 4)) 1 1 2 = true := by decide +kernel
theorem c4_120 : okV (ent (wa 4)) (ent (wb 4)) 1 2 0 = true := by decide +kernel
theorem c4_121 : okV (ent (wa 4)) (ent (wb 4)) 1 2 1 = true := by decide +kernel
theorem c4_122 : okV (ent (wa 4)) (ent (wb 4)) 1 2 2 = true := by decide +kernel
end BookCrossing.Flag
