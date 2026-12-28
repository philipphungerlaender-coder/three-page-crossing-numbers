import BookCrossing.K8.Small.E24.Cert
namespace BookCrossing.K8.Small.E24
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d12 : E.deadT [] [127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = true := by decide +kernel
theorem d13 : E.deadT [] [137, 138, 139, 140, 141, 142, 143, 146, 147, 148] = true := by decide +kernel
theorem d14 : E.deadT [] [149, 150, 151, 152, 153, 154, 155, 156, 157, 158] = true := by decide +kernel
theorem d15 : E.deadT [] [159, 160, 161, 162, 163, 164, 165, 166, 167, 169] = true := by decide +kernel
end BookCrossing.K8.Small.E24
