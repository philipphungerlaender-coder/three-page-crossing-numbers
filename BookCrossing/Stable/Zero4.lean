import BookCrossing.Stable.Mask
/-! Kernel checks for the cyclic order number 4: the inequality is strict except for the patterns in the lists. -/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag
-- one after the other, because every evaluation needs up to 2 GB of memory
set_option Elab.async false

theorem z4_000 : okP (ent (wa 4)) (ent (wb 4)) (env 0 0 0 0) (all4 4 0) = true := by decide +kernel
theorem z4_001 : okP (ent (wa 4)) (ent (wb 4)) (env 0 0 0 1) (all4 4 27) = true := by decide +kernel
theorem z4_010 : okP (ent (wa 4)) (ent (wb 4)) (env 0 0 1 0) (all4 4 9) = true := by decide +kernel
theorem z4_011 : okP (ent (wa 4)) (ent (wb 4)) (env 0 0 1 1) (all4 4 36) = true := by decide +kernel
theorem z4_012 : okP (ent (wa 4)) (ent (wb 4)) (env 0 0 1 2) (all4 4 63) = true := by decide +kernel
theorem z4_100 : okP (ent (wa 4)) (ent (wb 4)) (env 0 1 0 0) (all4 4 3) = true := by decide +kernel
theorem z4_101 : okP (ent (wa 4)) (ent (wb 4)) (env 0 1 0 1) (all4 4 30) = true := by decide +kernel
theorem z4_102 : okP (ent (wa 4)) (ent (wb 4)) (env 0 1 0 2) (all4 4 57) = true := by decide +kernel
theorem z4_110 : okP (ent (wa 4)) (ent (wb 4)) (env 0 1 1 0) (all4 4 12) = true := by decide +kernel
theorem z4_111 : okP (ent (wa 4)) (ent (wb 4)) (env 0 1 1 1) (all4 4 39) = true := by decide +kernel
theorem z4_112 : okP (ent (wa 4)) (ent (wb 4)) (env 0 1 1 2) (all4 4 66) = true := by decide +kernel
theorem z4_120 : okP (ent (wa 4)) (ent (wb 4)) (env 0 1 2 0) (all4 4 21) = true := by decide +kernel
theorem z4_121 : okP (ent (wa 4)) (ent (wb 4)) (env 0 1 2 1) (all4 4 48) = true := by decide +kernel
theorem z4_122 : okP (ent (wa 4)) (ent (wb 4)) (env 0 1 2 2) (all4 4 75) = true := by decide +kernel
end BookCrossing.Stable
