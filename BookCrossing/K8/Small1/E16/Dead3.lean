import BookCrossing.K8.Small1.E16.Cert
namespace BookCrossing.K8.Small1.E16
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d12 : E.deadT [] [128, 129, 130, 131, 132, 134, 135, 136, 137, 138] = true := by decide +kernel
theorem d13 : E.deadT [] [139, 140, 141, 142, 143, 145, 146, 147, 148, 149] = true := by decide +kernel
theorem d14 : E.deadT [] [150, 151, 152, 153, 154, 155, 156, 157, 158, 159] = true := by decide +kernel
theorem d15 : E.deadT [] [160, 161, 162, 163, 164, 165, 166, 167, 168, 169] = true := by decide +kernel
end BookCrossing.K8.Small1.E16
