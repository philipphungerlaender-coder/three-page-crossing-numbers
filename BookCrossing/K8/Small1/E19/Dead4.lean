import BookCrossing.K8.Small1.E19.Cert
namespace BookCrossing.K8.Small1.E19
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d16 : E.deadT [] [161, 162, 163, 164, 165, 166, 167, 168, 169, 170] = true := by decide +kernel
theorem d17 : E.deadT [] [171, 172, 173, 174, 175, 176, 177, 178, 179, 180] = true := by decide +kernel
theorem d18 : E.deadT [] [181, 182, 183, 184, 185, 186, 187, 188, 189, 190] = true := by decide +kernel
theorem d19 : E.deadT [] [191, 192, 193, 194, 195, 196, 197, 198, 199, 200] = true := by decide +kernel
end BookCrossing.K8.Small1.E19
