import BookCrossing.K8.Data
import BookCrossing.Weighted.WLower
/-! Small facts about the certificate for `m = 8`. -/
namespace BookCrossing.K8
open BookCrossing BookCrossing.Check BookCrossing.Cyclic BookCrossing.Weighted

theorem cap (d : Nat) (h : 2 * d ≤ 8) : Q8.cap d = true := by
  match d, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide +kernel
theorem ok_rT : ∀ φ, φ ∈ C8.rT → C8.okFn φ := by unfold CC.okFn; decide +kernel
theorem ok_rS : ∀ φ, φ ∈ C8.rS → C8.okFn φ := by unfold CC.okFn; decide +kernel
theorem ok_w : Q8.okW = true := by decide +kernel
theorem inv_A : Q8.inv 0 = true := by decide +kernel
theorem inv_B : Q8.inv 1 = true := by decide +kernel
theorem ok : Q8.Ok where
  hM := rfl
  hl := rfl
  ho := CC.ok_of ok_rT ok_rS (fun _ h => absurd h (List.not_mem_nil)) (fun _ h => absurd h (List.not_mem_nil))
  hw := WC.okW_sound _ ok_w
theorem geo : Geo 8 := by decide +kernel
theorem self : ∀ g : Fin 8, selfMax 8 g.val ≤ 28 := by decide +kernel
end BookCrossing.K8
