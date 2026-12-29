import BookCrossing.K8.Len.N15.Data
/-! The certificate for all types, for lists of 15 types. -/
namespace BookCrossing.K8.Len.N15
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

noncomputable def E : FC where
  k := 5
  c := 40
  v := 13
  M := 42956124
  mu := 4293553
  fam := [w1 13 41 f0, w2 13 41 f0, w1 13 41 f1, w2 13 41 f1, w1 13 41 f2, w2 13 41 f2]
  u := 106861
  w := 12
  qt := wideB 12 41 13 0 qs
  opt := opt
  sup := [(28, 1, 83880993), (28, 1, 100863597), (28, 1, 85094037)]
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
theorem num : FC.Num E 15 208 28 1 83880993 100863597 85094037 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩
end BookCrossing.K8.Len.N15
