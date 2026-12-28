import BookCrossing.K8.Small.E32.Cert
namespace BookCrossing.K8.Small.E32
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d16 : E.deadT [] [164, 165, 166, 167, 168, 169, 170, 171, 172, 173] = true := by decide +kernel
theorem d17 : E.deadT [] [174, 175, 176, 177, 179, 180, 181, 182, 183, 184] = true := by decide +kernel
theorem d18 : E.deadT [] [185, 186, 187, 188, 189, 190, 191, 192, 193, 194] = true := by decide +kernel
theorem d19 : E.deadT [] [196, 197, 198, 199, 200, 201, 202, 203, 204, 205] = true := by decide +kernel
end BookCrossing.K8.Small.E32
