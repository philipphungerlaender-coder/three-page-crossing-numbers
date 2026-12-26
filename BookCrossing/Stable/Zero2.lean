import BookCrossing.Stable.Mask
/-! Kernel checks for the cyclic order number 2: the inequality is strict except for the patterns in the lists. -/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag
-- one after the other, because every evaluation needs up to 2 GB of memory
set_option Elab.async false

theorem z2_000 : okP (ent (wa 2)) (ent (wb 2)) (env 0 0 0 0) (all4 2 0) = true := by decide +kernel
theorem z2_001 : okP (ent (wa 2)) (ent (wb 2)) (env 0 0 0 1) (all4 2 27) = true := by decide +kernel
theorem z2_010 : okP (ent (wa 2)) (ent (wb 2)) (env 0 0 1 0) (all4 2 9) = true := by decide +kernel
theorem z2_011 : okP (ent (wa 2)) (ent (wb 2)) (env 0 0 1 1) (all4 2 36) = true := by decide +kernel
theorem z2_012 : okP (ent (wa 2)) (ent (wb 2)) (env 0 0 1 2) (all4 2 63) = true := by decide +kernel
theorem z2_100 : okP (ent (wa 2)) (ent (wb 2)) (env 0 1 0 0) (all4 2 3) = true := by decide +kernel
theorem z2_101 : okP (ent (wa 2)) (ent (wb 2)) (env 0 1 0 1) (all4 2 30) = true := by decide +kernel
theorem z2_102 : okP (ent (wa 2)) (ent (wb 2)) (env 0 1 0 2) (all4 2 57) = true := by decide +kernel
theorem z2_110 : okP (ent (wa 2)) (ent (wb 2)) (env 0 1 1 0) (all4 2 12) = true := by decide +kernel
theorem z2_111 : okP (ent (wa 2)) (ent (wb 2)) (env 0 1 1 1) (all4 2 39) = true := by decide +kernel
theorem z2_112 : okP (ent (wa 2)) (ent (wb 2)) (env 0 1 1 2) (all4 2 66) = true := by decide +kernel
theorem z2_120 : okP (ent (wa 2)) (ent (wb 2)) (env 0 1 2 0) (all4 2 21) = true := by decide +kernel
theorem z2_121 : okP (ent (wa 2)) (ent (wb 2)) (env 0 1 2 1) (all4 2 48) = true := by decide +kernel
theorem z2_122 : okP (ent (wa 2)) (ent (wb 2)) (env 0 1 2 2) (all4 2 75) = true := by decide +kernel
end BookCrossing.Stable
