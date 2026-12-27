import BookCrossing.K9.Vectors
/-! Checks for the vectors: all pairs of types with 10 crossings with a triple of the base cluster. These types are in the gaps 0, 3 and 6. -/
namespace BookCrossing.K9
open BookCrossing.Cyclic
set_option Elab.async false
theorem near_XX0 : checkXX 9 NK XA 0 (XA.getD 0 []) = true := by decide +kernel
theorem near_XX3 : checkXX 9 NK XA 3 (XA.getD 3 []) = true := by decide +kernel
theorem near_XX6 : checkXX 9 NK XA 6 (XA.getD 6 []) = true := by decide +kernel
theorem near_XX : ∀ d, d < 9 → ∀ x, x ∈ XA.getD d [] → rowT 9 (testXX NK x) x.X XA d x.c (List.range (Nat.succ (Nat.div 9 2))) = true := by
  intro d hd
  match d, hd with
  | 0, _ => exact allL_sound near_XX0
  | 3, _ => exact allL_sound near_XX3
  | 6, _ => exact allL_sound near_XX6
  | 1, _ | 2, _ | 4, _ | 5, _ | 7, _ | 8, _ => exact fun x h => absurd h List.not_mem_nil
end BookCrossing.K9
