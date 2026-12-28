import BookCrossing.K8.Small.E23.Cert
namespace BookCrossing.K8.Small.E23
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d12 : E.deadT [] [131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = true := by decide +kernel
theorem d13 : E.deadT [] [141, 142, 143, 146, 147, 148, 149, 150, 151, 152] = true := by decide +kernel
theorem d14 : E.deadT [] [153, 154, 155, 156, 157, 158, 159, 160, 161, 162] = true := by decide +kernel
theorem d15 : E.deadT [] [163, 164, 166, 167, 169, 170, 171, 172, 173, 174] = true := by decide +kernel
end BookCrossing.K8.Small.E23
