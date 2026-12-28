import BookCrossing.K8.Small.E23.Cert
namespace BookCrossing.K8.Small.E23
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d4 : E.deadT [] [43, 44, 45, 46, 47, 48, 49, 50, 51, 52] = true := by decide +kernel
theorem d5 : E.deadT [] [53, 54, 55, 56, 57, 58, 59, 60, 61, 63] = true := by decide +kernel
theorem d6 : E.deadT [] [64, 66, 67, 68, 69, 70, 71, 72, 73, 74] = true := by decide +kernel
theorem d7 : E.deadT [] [76, 78, 79, 80, 81, 82, 83, 84, 85, 86] = true := by decide +kernel
end BookCrossing.K8.Small.E23
