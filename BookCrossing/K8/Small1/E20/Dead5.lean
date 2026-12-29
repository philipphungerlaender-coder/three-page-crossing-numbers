import BookCrossing.K8.Small1.E20.Cert
namespace BookCrossing.K8.Small1.E20
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d20 : E.deadT [] [201, 202, 203, 204, 205, 206, 207, 208, 209, 210] = true := by decide +kernel
theorem d21 : E.deadT [] [211, 212, 213, 214, 215, 216, 217, 218, 219, 220] = true := by decide +kernel
theorem d22 : E.deadT [] [221, 222, 223, 224, 225, 226, 227, 228, 229, 230] = true := by decide +kernel
theorem d23 : E.deadT [] [231, 232, 233, 234, 236, 237, 238, 239, 240, 241] = true := by decide +kernel
end BookCrossing.K8.Small1.E20
