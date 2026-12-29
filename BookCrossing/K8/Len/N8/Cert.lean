import BookCrossing.K8.Len.N8.Data
/-! The certificate for all types, for lists of 8 types. -/
namespace BookCrossing.K8.Len.N8
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

noncomputable def E : FC where
  k := 5
  c := 37
  v := 12
  M := 13612383
  mu := 750781
  fam := [w1 12 38 f0, w2 12 38 f0, w1 12 38 f1, w2 12 38 f1, w1 12 38 f2, w2 12 38 f2]
  u := 30442
  w := 12
  qt := wideB 12 38 13 0 qs
  opt := opt
  sup := [(14, 1, 20637447), (14, 1, 29314627), (14, 1, 21877045)]
theorem cap : E.Cap where
  v0 := by decide +kernel
  vb := by decide +kernel
  wb := by decide +kernel
  n1 := by decide +kernel
  n2 := by decide +kernel
  n3 := by decide +kernel
  n4 := by decide +kernel
  n5 := by decide +kernel
theorem facts : E.Facts where
  k2 := by decide +kernel
  cap := cap
  geo := by decide +kernel
  q1 := by decide +kernel
  q2 := by decide +kernel
  closed := by decide +kernel
  opt := by decide +kernel
  mask := by decide +kernel
theorem num : FC.Num E 8 45 14 1 20637447 29314627 21877045 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩
end BookCrossing.K8.Len.N8
