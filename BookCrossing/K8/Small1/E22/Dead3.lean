import BookCrossing.K8.Small1.E22.Cert
namespace BookCrossing.K8.Small1.E22
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d12 : E.deadT [] [122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = true := by decide +kernel
theorem d13 : E.deadT [] [132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = true := by decide +kernel
theorem d14 : E.deadT [] [142, 143, 144, 145, 146, 147, 148, 149, 150, 151] = true := by decide +kernel
theorem d15 : E.deadT [] [152, 153, 154, 155, 156, 157, 158, 159, 160, 161] = true := by decide +kernel
end BookCrossing.K8.Small1.E22
