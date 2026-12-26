import BookCrossing.K6.Data
/-! Small facts about the certificates for `m = 6`. -/
namespace BookCrossing.K6
open BookCrossing BookCrossing.Check BookCrossing.Cyclic

theorem cap : ∀ d, d < 7 → C6.cap d = true := by decide +kernel
theorem ok_rT : ∀ φ, φ ∈ C6.rT → C6.okFn φ := by unfold CC.okFn; decide +kernel
theorem ok_rS : ∀ φ, φ ∈ C6.rS → C6.okFn φ := by unfold CC.okFn; decide +kernel
theorem ok_kT : ∀ φ, φ ∈ C6.kT → C6.okTab φ.o (φ.lit 0) = true := by decide +kernel
theorem ok_kS : ∀ φ, φ ∈ C6.kS → C6.okTab φ.o (φ.lit 0) = true := by decide +kernel
theorem ok : C6.Ok := CC.ok_of ok_rT ok_rS ok_kT ok_kS
theorem geo : Geo 6 := by decide +kernel
theorem first : C6.hCheck h a1 a2 = true := by decide +kernel
theorem self1 : C6.selfT S a1 = true := by decide +kernel
theorem self2 : C6.selfT S a2 = true := by decide +kernel
end BookCrossing.K6
