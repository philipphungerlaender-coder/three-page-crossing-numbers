import BookCrossing.K8.Small1.E17.Cert
namespace BookCrossing.K8.Small1.E17
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d12 : E.deadT [] [132, 135, 136, 137, 138, 139, 140, 141, 142, 143] = true := by decide +kernel
theorem d13 : E.deadT [] [145, 146, 148, 149, 150, 151, 152, 153, 154, 155] = true := by decide +kernel
theorem d14 : E.deadT [] [156, 157, 158, 159, 160, 161, 162, 163, 164, 165] = true := by decide +kernel
theorem d15 : E.deadT [] [166, 167, 168, 169, 170, 171, 172, 173, 174, 175] = true := by decide +kernel
end BookCrossing.K8.Small1.E17
