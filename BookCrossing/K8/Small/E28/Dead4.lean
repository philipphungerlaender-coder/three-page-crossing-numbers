import BookCrossing.K8.Small.E28.Cert
namespace BookCrossing.K8.Small.E28
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d16 : E.deadT [] [166, 167, 169, 170, 171, 172, 173, 174, 175, 176] = true := by decide +kernel
theorem d17 : E.deadT [] [177, 179, 180, 181, 182, 183, 184, 185, 186, 188] = true := by decide +kernel
theorem d18 : E.deadT [] [189, 190, 191, 192, 193, 194, 196, 197, 198, 199] = true := by decide +kernel
theorem d19 : E.deadT [] [200, 201, 202, 203, 204, 205, 207, 208, 209, 210] = true := by decide +kernel
end BookCrossing.K8.Small.E28
