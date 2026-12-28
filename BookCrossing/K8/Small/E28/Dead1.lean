import BookCrossing.K8.Small.E28.Cert
namespace BookCrossing.K8.Small.E28
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d4 : E.deadT [] [28, 29, 30, 31, 32, 33, 34, 35, 36, 37] = true := by decide +kernel
theorem d5 : E.deadT [] [38, 39, 40, 44, 45, 46, 47, 48, 49, 50] = true := by decide +kernel
theorem d6 : E.deadT [] [51, 52, 53, 54, 55, 56, 57, 58, 59, 60] = true := by decide +kernel
theorem d7 : E.deadT [] [61, 62, 63, 64, 66, 67, 68, 69, 70, 71] = true := by decide +kernel
end BookCrossing.K8.Small.E28
