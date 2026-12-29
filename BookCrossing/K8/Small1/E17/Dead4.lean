import BookCrossing.K8.Small1.E17.Cert
namespace BookCrossing.K8.Small1.E17
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d16 : E.deadT [] [176, 177, 178, 179, 180, 181, 182, 183, 184, 186] = true := by decide +kernel
theorem d17 : E.deadT [] [187, 188, 189, 190, 191, 192, 195, 196, 197, 198] = true := by decide +kernel
theorem d18 : E.deadT [] [199, 200, 201, 202, 203, 204, 205, 206, 207, 208] = true := by decide +kernel
theorem d19 : E.deadT [] [209, 210, 211, 212, 213, 214, 215, 216, 217, 218] = true := by decide +kernel
end BookCrossing.K8.Small1.E17
