import BookCrossing.K8.Small.E22.Cert
namespace BookCrossing.K8.Small.E22
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d4 : E.deadT [] [114, 117, 118, 119, 120, 127, 128, 129, 130, 132] = true := by decide +kernel
theorem d5 : E.deadT [] [140, 142, 147, 150, 152, 153, 155, 158, 161, 162] = true := by decide +kernel
theorem d6 : E.deadT [] [169, 176, 183, 186, 192, 199, 201, 204, 206, 209] = true := by decide +kernel
theorem d7 : E.deadT [] [210, 211, 214] = true := by decide +kernel
end BookCrossing.K8.Small.E22
