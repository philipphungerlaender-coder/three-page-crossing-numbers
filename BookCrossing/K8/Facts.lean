import BookCrossing.K8.Cert
/-! Small facts about the certificates for `m = 8`. -/
namespace BookCrossing.K8
open BookCrossing BookCrossing.Cyclic
set_option Elab.async false

theorem capC8 : C8.Cap where
  v0 := by decide +kernel
  vb := by decide +kernel
  wb := by decide +kernel
  n1 := by decide +kernel
  n2 := by decide +kernel
  n3 := by decide +kernel
  n4 := by decide +kernel
  n5 := by decide +kernel
theorem factsC8 : C8.Facts where
  k2 := by decide +kernel
  cap := capC8
  geo := by decide +kernel
  q1 := by decide +kernel
  q2 := by decide +kernel
  closed := by decide +kernel
  opt := by decide +kernel
  mask := by decide +kernel
theorem capD8 : D8.Cap where
  v0 := by decide +kernel
  vb := by decide +kernel
  wb := by decide +kernel
  n1 := by decide +kernel
  n2 := by decide +kernel
  n3 := by decide +kernel
  n4 := by decide +kernel
  n5 := by decide +kernel
theorem factsD8 : D8.Facts where
  k2 := by decide +kernel
  cap := capD8
  geo := by decide +kernel
  q1 := by decide +kernel
  q2 := by decide +kernel
  closed := by decide +kernel
  opt := by decide +kernel
  mask := by decide +kernel
end BookCrossing.K8
