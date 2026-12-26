import BookCrossing.Stable.Mask
/-! Kernel checks for the cyclic order number 0: the inequality is strict except for the patterns in the lists. -/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag
-- one after the other, because every evaluation needs up to 2 GB of memory
set_option Elab.async false

theorem z0_000 : okP (ent (wa 0)) (ent (wb 0)) (env 0 0 0 0) (all4 0 0) = true := by decide +kernel
theorem z0_001 : okP (ent (wa 0)) (ent (wb 0)) (env 0 0 0 1) (all4 0 27) = true := by decide +kernel
theorem z0_010 : okP (ent (wa 0)) (ent (wb 0)) (env 0 0 1 0) (all4 0 9) = true := by decide +kernel
theorem z0_011 : okP (ent (wa 0)) (ent (wb 0)) (env 0 0 1 1) (all4 0 36) = true := by decide +kernel
theorem z0_012 : okP (ent (wa 0)) (ent (wb 0)) (env 0 0 1 2) (all4 0 63) = true := by decide +kernel
theorem z0_100 : okP (ent (wa 0)) (ent (wb 0)) (env 0 1 0 0) (all4 0 3) = true := by decide +kernel
theorem z0_101 : okP (ent (wa 0)) (ent (wb 0)) (env 0 1 0 1) (all4 0 30) = true := by decide +kernel
theorem z0_102 : okP (ent (wa 0)) (ent (wb 0)) (env 0 1 0 2) (all4 0 57) = true := by decide +kernel
theorem z0_110 : okP (ent (wa 0)) (ent (wb 0)) (env 0 1 1 0) (all4 0 12) = true := by decide +kernel
theorem z0_111 : okP (ent (wa 0)) (ent (wb 0)) (env 0 1 1 1) (all4 0 39) = true := by decide +kernel
theorem z0_112 : okP (ent (wa 0)) (ent (wb 0)) (env 0 1 1 2) (all4 0 66) = true := by decide +kernel
theorem z0_120 : okP (ent (wa 0)) (ent (wb 0)) (env 0 1 2 0) (all4 0 21) = true := by decide +kernel
theorem z0_121 : okP (ent (wa 0)) (ent (wb 0)) (env 0 1 2 1) (all4 0 48) = true := by decide +kernel
theorem z0_122 : okP (ent (wa 0)) (ent (wb 0)) (env 0 1 2 2) (all4 0 75) = true := by decide +kernel
end BookCrossing.Stable
