import BookCrossing.K9.Data
/-! Small facts about the certificates for `m = 9`. -/
namespace BookCrossing.K9
open BookCrossing BookCrossing.Check BookCrossing.Cyclic

theorem cap : ∀ d, d < 10 → C9.cap d = true := by decide +kernel
theorem ok_rT : ∀ φ, φ ∈ C9.rT → C9.okFn φ := by unfold CC.okFn; decide +kernel
theorem ok_rS : ∀ φ, φ ∈ C9.rS → C9.okFn φ := by unfold CC.okFn; decide +kernel
theorem ok_kT : ∀ φ, φ ∈ C9.kT → C9.okTab φ.o (φ.lit 0) = true := by decide +kernel
theorem ok_kS : ∀ φ, φ ∈ C9.kS → C9.okTab φ.o (φ.lit 0) = true := by decide +kernel
theorem ok : C9.Ok := CC.ok_of ok_rT ok_rS ok_kT ok_kS
theorem geo : Geo 9 := by decide +kernel
theorem first : C9.hCheck h a1 a2 = true := by decide +kernel
theorem self1 : C9.selfT S a1 = true := by decide +kernel
theorem self2 : C9.selfT S a2 = true := by decide +kernel
end BookCrossing.K9
