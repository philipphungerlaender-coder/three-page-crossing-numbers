import BookCrossing.K8.Small.E32.Cert
namespace BookCrossing.K8.Small.E32
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d12 : E.deadT [] [123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = true := by decide +kernel
theorem d13 : E.deadT [] [133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = true := by decide +kernel
theorem d14 : E.deadT [] [143, 144, 146, 147, 148, 149, 150, 151, 152, 153] = true := by decide +kernel
theorem d15 : E.deadT [] [154, 155, 156, 157, 158, 159, 160, 161, 162, 163] = true := by decide +kernel
end BookCrossing.K8.Small.E32
