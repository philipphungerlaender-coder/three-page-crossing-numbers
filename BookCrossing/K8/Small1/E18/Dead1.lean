import BookCrossing.K8.Small1.E18.Cert
namespace BookCrossing.K8.Small1.E18
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d4 : E.deadT [] [41, 42, 43, 44, 45, 46, 47, 48, 49, 50] = true := by decide +kernel
theorem d5 : E.deadT [] [51, 52, 53, 54, 55, 56, 57, 58, 59, 60] = true := by decide +kernel
theorem d6 : E.deadT [] [61, 62, 63, 64, 65, 66, 67, 68, 69, 70] = true := by decide +kernel
theorem d7 : E.deadT [] [71, 72, 73, 74, 75, 76, 77, 78, 79, 80] = true := by decide +kernel
end BookCrossing.K8.Small1.E18
