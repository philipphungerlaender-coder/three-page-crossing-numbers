import BookCrossing.K8.Small.E23.Cert
namespace BookCrossing.K8.Small.E23
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d16 : E.deadT [] [175, 176, 177, 179, 181, 182, 183, 184, 185, 186] = true := by decide +kernel
theorem d17 : E.deadT [] [187, 188, 189, 190, 191, 192, 193, 194, 197, 198] = true := by decide +kernel
theorem d18 : E.deadT [] [199, 200, 201, 202, 204, 205, 206, 208, 209, 210] = true := by decide +kernel
theorem d19 : E.deadT [] [211, 212, 213, 214, 215] = true := by decide +kernel
end BookCrossing.K8.Small.E23
