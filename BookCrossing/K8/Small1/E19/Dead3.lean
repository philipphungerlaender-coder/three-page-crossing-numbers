import BookCrossing.K8.Small1.E19.Cert
namespace BookCrossing.K8.Small1.E19
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d12 : E.deadT [] [121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = true := by decide +kernel
theorem d13 : E.deadT [] [131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = true := by decide +kernel
theorem d14 : E.deadT [] [141, 142, 143, 144, 145, 146, 147, 148, 149, 150] = true := by decide +kernel
theorem d15 : E.deadT [] [151, 152, 153, 154, 155, 156, 157, 158, 159, 160] = true := by decide +kernel
end BookCrossing.K8.Small1.E19
