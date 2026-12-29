import BookCrossing.K8.Small1.E18.Cert
namespace BookCrossing.K8.Small1.E18
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d16 : E.deadT [] [168, 169, 170, 171, 172, 173, 174, 175, 176, 177] = true := by decide +kernel
theorem d17 : E.deadT [] [178, 179, 180, 181, 182, 183, 184, 186, 187, 188] = true := by decide +kernel
theorem d18 : E.deadT [] [189, 190, 191, 192, 193, 194, 195, 196, 197, 198] = true := by decide +kernel
theorem d19 : E.deadT [] [199, 200, 201, 202, 203, 204, 205, 206, 207, 208] = true := by decide +kernel
end BookCrossing.K8.Small1.E18
