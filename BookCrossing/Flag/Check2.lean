import BookCrossing.Flag.Word
import BookCrossing.Flag.Reduce
/-! The inequality for the cyclic order number 2: one evaluation in the kernel for every choice of the pages of four edges. -/
namespace BookCrossing.Flag
-- one after the other, because every evaluation needs up to 1 GB of memory
set_option Elab.async false
theorem c2_000 : okV (ent (wa 2)) (ent (wb 2)) 0 0 0 = true := by decide +kernel
theorem c2_001 : okV (ent (wa 2)) (ent (wb 2)) 0 0 1 = true := by decide +kernel
theorem c2_010 : okV (ent (wa 2)) (ent (wb 2)) 0 1 0 = true := by decide +kernel
theorem c2_011 : okV (ent (wa 2)) (ent (wb 2)) 0 1 1 = true := by decide +kernel
theorem c2_012 : okV (ent (wa 2)) (ent (wb 2)) 0 1 2 = true := by decide +kernel
theorem c2_100 : okV (ent (wa 2)) (ent (wb 2)) 1 0 0 = true := by decide +kernel
theorem c2_101 : okV (ent (wa 2)) (ent (wb 2)) 1 0 1 = true := by decide +kernel
theorem c2_102 : okV (ent (wa 2)) (ent (wb 2)) 1 0 2 = true := by decide +kernel
theorem c2_110 : okV (ent (wa 2)) (ent (wb 2)) 1 1 0 = true := by decide +kernel
theorem c2_111 : okV (ent (wa 2)) (ent (wb 2)) 1 1 1 = true := by decide +kernel
theorem c2_112 : okV (ent (wa 2)) (ent (wb 2)) 1 1 2 = true := by decide +kernel
theorem c2_120 : okV (ent (wa 2)) (ent (wb 2)) 1 2 0 = true := by decide +kernel
theorem c2_121 : okV (ent (wa 2)) (ent (wb 2)) 1 2 1 = true := by decide +kernel
theorem c2_122 : okV (ent (wa 2)) (ent (wb 2)) 1 2 2 = true := by decide +kernel
end BookCrossing.Flag
