import BookCrossing.Stable.Mask
/-! Kernel checks for the cyclic order number 1: the inequality is strict except for the patterns in the lists. -/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag
-- one after the other, because every evaluation needs up to 2 GB of memory
set_option Elab.async false

theorem z1_000 : okP (ent (wa 1)) (ent (wb 1)) (env 0 0 0 0) (all4 1 0) = true := by decide +kernel
theorem z1_001 : okP (ent (wa 1)) (ent (wb 1)) (env 0 0 0 1) (all4 1 27) = true := by decide +kernel
theorem z1_010 : okP (ent (wa 1)) (ent (wb 1)) (env 0 0 1 0) (all4 1 9) = true := by decide +kernel
theorem z1_011 : okP (ent (wa 1)) (ent (wb 1)) (env 0 0 1 1) (all4 1 36) = true := by decide +kernel
theorem z1_012 : okP (ent (wa 1)) (ent (wb 1)) (env 0 0 1 2) (all4 1 63) = true := by decide +kernel
theorem z1_100 : okP (ent (wa 1)) (ent (wb 1)) (env 0 1 0 0) (all4 1 3) = true := by decide +kernel
theorem z1_101 : okP (ent (wa 1)) (ent (wb 1)) (env 0 1 0 1) (all4 1 30) = true := by decide +kernel
theorem z1_102 : okP (ent (wa 1)) (ent (wb 1)) (env 0 1 0 2) (all4 1 57) = true := by decide +kernel
theorem z1_110 : okP (ent (wa 1)) (ent (wb 1)) (env 0 1 1 0) (all4 1 12) = true := by decide +kernel
theorem z1_111 : okP (ent (wa 1)) (ent (wb 1)) (env 0 1 1 1) (all4 1 39) = true := by decide +kernel
theorem z1_112 : okP (ent (wa 1)) (ent (wb 1)) (env 0 1 1 2) (all4 1 66) = true := by decide +kernel
theorem z1_120 : okP (ent (wa 1)) (ent (wb 1)) (env 0 1 2 0) (all4 1 21) = true := by decide +kernel
theorem z1_121 : okP (ent (wa 1)) (ent (wb 1)) (env 0 1 2 1) (all4 1 48) = true := by decide +kernel
theorem z1_122 : okP (ent (wa 1)) (ent (wb 1)) (env 0 1 2 2) (all4 1 75) = true := by decide +kernel
end BookCrossing.Stable
