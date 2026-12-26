import BookCrossing.Flag.Word
import BookCrossing.Flag.Reduce
/-! The inequality for the cyclic order number 3: one evaluation in the kernel for every choice of the pages of four edges. -/
namespace BookCrossing.Flag
-- one after the other, because every evaluation needs up to 1 GB of memory
set_option Elab.async false
theorem c3_000 : okV (ent (wa 3)) (ent (wb 3)) 0 0 0 = true := by decide +kernel
theorem c3_001 : okV (ent (wa 3)) (ent (wb 3)) 0 0 1 = true := by decide +kernel
theorem c3_010 : okV (ent (wa 3)) (ent (wb 3)) 0 1 0 = true := by decide +kernel
theorem c3_011 : okV (ent (wa 3)) (ent (wb 3)) 0 1 1 = true := by decide +kernel
theorem c3_012 : okV (ent (wa 3)) (ent (wb 3)) 0 1 2 = true := by decide +kernel
theorem c3_100 : okV (ent (wa 3)) (ent (wb 3)) 1 0 0 = true := by decide +kernel
theorem c3_101 : okV (ent (wa 3)) (ent (wb 3)) 1 0 1 = true := by decide +kernel
theorem c3_102 : okV (ent (wa 3)) (ent (wb 3)) 1 0 2 = true := by decide +kernel
theorem c3_110 : okV (ent (wa 3)) (ent (wb 3)) 1 1 0 = true := by decide +kernel
theorem c3_111 : okV (ent (wa 3)) (ent (wb 3)) 1 1 1 = true := by decide +kernel
theorem c3_112 : okV (ent (wa 3)) (ent (wb 3)) 1 1 2 = true := by decide +kernel
theorem c3_120 : okV (ent (wa 3)) (ent (wb 3)) 1 2 0 = true := by decide +kernel
theorem c3_121 : okV (ent (wa 3)) (ent (wb 3)) 1 2 1 = true := by decide +kernel
theorem c3_122 : okV (ent (wa 3)) (ent (wb 3)) 1 2 2 = true := by decide +kernel
end BookCrossing.Flag
