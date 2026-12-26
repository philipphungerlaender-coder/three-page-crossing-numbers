import BookCrossing.K9.Data
import BookCrossing.Cyclic.Lower
/-! Small facts about the certificate for `m = 9`. -/
namespace BookCrossing.K9
open BookCrossing BookCrossing.Check BookCrossing.Cyclic

theorem cap (d : Nat) (h : 2 * d ≤ 9) : C9.cap d = true := by
  match d, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide +kernel
theorem ok_rT : ∀ φ, φ ∈ C9.rT → C9.okFn φ := by unfold CC.okFn; decide +kernel
theorem ok_rS : ∀ φ, φ ∈ C9.rS → C9.okFn φ := by unfold CC.okFn; decide +kernel
theorem ok_kT : ∀ φ, φ ∈ C9.kT → C9.okTab φ.o (φ.lit 0) = true := by decide +kernel
theorem ok_kS : ∀ φ, φ ∈ C9.kS → C9.okTab φ.o (φ.lit 0) = true := by decide +kernel
theorem ok : C9.Ok := CC.ok_of ok_rT ok_rS ok_kT ok_kS
theorem geo : Geo 9 := by decide +kernel
theorem self : ∀ g : Fin 9, selfMax 9 g.val ≤ 36 := by decide +kernel
end BookCrossing.K9
