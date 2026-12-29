import BookCrossing.K8.Small1.E16.Cert
namespace BookCrossing.K8.Small1.E16
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d16 : E.deadT [] [170, 171, 172, 173, 174, 175, 176, 177, 178, 179] = true := by decide +kernel
theorem d17 : E.deadT [] [180, 181, 182, 183, 184, 186, 187, 188, 189, 190] = true := by decide +kernel
theorem d18 : E.deadT [] [191, 192, 193, 195, 196, 197, 198, 199, 200, 201] = true := by decide +kernel
theorem d19 : E.deadT [] [202, 203, 204, 205, 206, 207, 208, 209, 210, 211] = true := by decide +kernel
end BookCrossing.K8.Small1.E16
