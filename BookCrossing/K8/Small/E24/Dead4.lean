import BookCrossing.K8.Small.E24.Cert
namespace BookCrossing.K8.Small.E24
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d16 : E.deadT [] [170, 171, 172, 173, 174, 175, 176, 177, 179, 180] = true := by decide +kernel
theorem d17 : E.deadT [] [181, 182, 183, 184, 185, 186, 187, 188, 189, 190] = true := by decide +kernel
theorem d18 : E.deadT [] [191, 192, 193, 194, 196, 197, 198, 199, 200, 201] = true := by decide +kernel
theorem d19 : E.deadT [] [202, 203, 204, 205, 206, 207, 208, 209, 210, 211] = true := by decide +kernel
end BookCrossing.K8.Small.E24
