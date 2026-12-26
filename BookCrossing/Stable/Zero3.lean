import BookCrossing.Stable.Mask
/-! Kernel checks for the cyclic order number 3: the inequality is strict except for the patterns in the lists. -/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag
-- one after the other, because every evaluation needs up to 2 GB of memory
set_option Elab.async false

theorem z3_000 : okP (ent (wa 3)) (ent (wb 3)) (env 0 0 0 0) (all4 3 0) = true := by decide +kernel
theorem z3_001 : okP (ent (wa 3)) (ent (wb 3)) (env 0 0 0 1) (all4 3 27) = true := by decide +kernel
theorem z3_010 : okP (ent (wa 3)) (ent (wb 3)) (env 0 0 1 0) (all4 3 9) = true := by decide +kernel
theorem z3_011 : okP (ent (wa 3)) (ent (wb 3)) (env 0 0 1 1) (all4 3 36) = true := by decide +kernel
theorem z3_012 : okP (ent (wa 3)) (ent (wb 3)) (env 0 0 1 2) (all4 3 63) = true := by decide +kernel
theorem z3_100 : okP (ent (wa 3)) (ent (wb 3)) (env 0 1 0 0) (all4 3 3) = true := by decide +kernel
theorem z3_101 : okP (ent (wa 3)) (ent (wb 3)) (env 0 1 0 1) (all4 3 30) = true := by decide +kernel
theorem z3_102 : okP (ent (wa 3)) (ent (wb 3)) (env 0 1 0 2) (all4 3 57) = true := by decide +kernel
theorem z3_110 : okP (ent (wa 3)) (ent (wb 3)) (env 0 1 1 0) (all4 3 12) = true := by decide +kernel
theorem z3_111 : okP (ent (wa 3)) (ent (wb 3)) (env 0 1 1 1) (all4 3 39) = true := by decide +kernel
theorem z3_112 : okP (ent (wa 3)) (ent (wb 3)) (env 0 1 1 2) (all4 3 66) = true := by decide +kernel
theorem z3_120 : okP (ent (wa 3)) (ent (wb 3)) (env 0 1 2 0) (all4 3 21) = true := by decide +kernel
theorem z3_121 : okP (ent (wa 3)) (ent (wb 3)) (env 0 1 2 1) (all4 3 48) = true := by decide +kernel
theorem z3_122 : okP (ent (wa 3)) (ent (wb 3)) (env 0 1 2 2) (all4 3 75) = true := by decide +kernel
end BookCrossing.Stable
