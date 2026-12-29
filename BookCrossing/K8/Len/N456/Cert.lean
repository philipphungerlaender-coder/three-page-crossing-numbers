import BookCrossing.K8.Len.N456.Data
/-! The certificate for all types, for lists of 4, 5 and 6 types. -/
namespace BookCrossing.K8.Len.N456
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

noncomputable def E : FC where
  k := 5
  c := 36
  v := 12
  M := 16643527
  mu := 340687
  fam := [w1 12 37 f0, w2 12 37 f0, w1 12 37 f1, w2 12 37 f1, w1 12 37 f2, w2 12 37 f2]
  u := 36076
  w := 12
  qt := wideB 12 37 13 0 qs
  opt := opt
  sup := [(6, 1, 2773921), (6, 1, 2773922), (6, 1, 2773922), (8, 1, 13314821), (8, 1, 13314824), (8, 1, 13314822), (10, 1, 18862663), (10, 1, 18862668), (10, 1, 18862664)]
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
theorem num4 : FC.Num E 4 1 6 1 2773921 2773922 2773922 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩
theorem num5 : FC.Num E 5 8 8 1 13314821 13314824 13314822 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩
theorem num6 : FC.Num E 6 17 10 1 18862663 18862668 18862664 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩
end BookCrossing.K8.Len.N456
