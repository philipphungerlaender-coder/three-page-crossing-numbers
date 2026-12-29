import BookCrossing.K8.Small1.E22.Cert
namespace BookCrossing.K8.Small1.E22
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d20 : E.deadT [] [204, 205, 206, 207, 208, 209, 210, 211, 212, 213] = true := by decide +kernel
theorem d21 : E.deadT [] [214, 215, 216, 217, 218, 219, 220, 221, 222, 223] = true := by decide +kernel
theorem d22 : E.deadT [] [224, 225, 226, 227, 228, 229, 230, 231, 232, 233] = true := by decide +kernel
theorem d23 : E.deadT [] [234, 235, 236, 237, 238, 239, 240, 241, 242, 243] = true := by decide +kernel
end BookCrossing.K8.Small1.E22
