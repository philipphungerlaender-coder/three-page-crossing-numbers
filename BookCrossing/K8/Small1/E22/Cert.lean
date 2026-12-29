import BookCrossing.K8.Small1.E22.Data
/-! The certificate and small facts about it. -/
namespace BookCrossing.K8.Small1.E22
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

noncomputable def E : DC where
  c := 45
  v := 14
  w := 12
  Q := 315
  M := 225678331
  mu := 10324445
  u := 512100
  fam := [DC.fA 14 46 t0, DC.fB 14 46 315 151 4 mS t0, DC.fA 14 46 t1, DC.fB 14 46 315 151 4 mS t1, DC.fA 14 46 t2, DC.fB 14 46 315 151 4 mS t2, DC.fA 14 46 t3, DC.fB 14 46 315 151 4 mS t3, DC.fA 14 46 t4, DC.fB 14 46 315 151 4 mS t4, DC.fA 14 46 t5, DC.fB 14 46 315 151 4 mS t5, DC.fA 14 46 t6, DC.fB 14 46 315 151 4 mS t6, DC.fA 14 46 t7, DC.fB 14 46 315 151 4 mS t7]
  q := wide2 12 736 11 0 qs
  ind := ind 46
  cds := cds
  inv := inv
  mA := mA
  mB := mB
  opt := opt
theorem val : allL (DC.valT E.v E.t E.N) E.fam = true := by decide +kernel
theorem q1 : DC.qT E.w E.t E.N E.q = true := by decide +kernel
theorem q2 : DC.qB E.t E.Q E.q = true := by decide +kernel
theorem tE : E.t = 46 := by decide +kernel
theorem nE : E.N = 1890 := by decide +kernel
theorem cE : E.cds = cds := rfl
theorem iE : E.ind = ind 46 := by delta E; dsimp only
theorem vE : E.inv = inv := rfl
theorem m1 : DC.markT E.t E.N E.cds E.ind = true := by rw [tE, nE, cE, iE]; exact mark0
theorem m2 : DC.invT E.N E.cds E.inv = true := by rw [nE, cE, vE]; exact inv0
theorem facts : E.Facts := DC.facts_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) val q1 q2 m1 m2 actA actB (by decide +kernel) opt8 opt3
theorem cap : E.Cap := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem optIn : E.optIn = true := by decide +kernel
theorem cov : DC.covT E = true := by decide +kernel
end BookCrossing.K8.Small1.E22
