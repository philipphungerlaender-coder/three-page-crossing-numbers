import BookCrossing.K8.Small1.E21.Cert
namespace BookCrossing.K8.Small1.E21
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d16 : E.deadT [] [165, 166, 167, 168, 169, 170, 171, 172, 173, 174] = true := by decide +kernel
theorem d17 : E.deadT [] [175, 176, 177, 178, 179, 180, 181, 182, 183, 184] = true := by decide +kernel
theorem d18 : E.deadT [] [186, 187, 188, 189, 190, 191, 192, 194, 195, 196] = true := by decide +kernel
theorem d19 : E.deadT [] [197, 198, 199, 200, 201, 202, 203, 204, 205, 206] = true := by decide +kernel
end BookCrossing.K8.Small1.E21
