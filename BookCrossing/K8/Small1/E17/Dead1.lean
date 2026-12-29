import BookCrossing.K8.Small1.E17.Cert
namespace BookCrossing.K8.Small1.E17
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d4 : E.deadT [] [41, 44, 45, 46, 47, 48, 49, 50, 51, 52] = true := by decide +kernel
theorem d5 : E.deadT [] [53, 54, 55, 56, 57, 58, 59, 60, 61, 62] = true := by decide +kernel
theorem d6 : E.deadT [] [63, 64, 65, 66, 67, 68, 69, 70, 71, 72] = true := by decide +kernel
theorem d7 : E.deadT [] [73, 74, 75, 76, 77, 78, 79, 80, 81, 82] = true := by decide +kernel
end BookCrossing.K8.Small1.E17
