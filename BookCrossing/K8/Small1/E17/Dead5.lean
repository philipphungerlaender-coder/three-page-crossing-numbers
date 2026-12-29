import BookCrossing.K8.Small1.E17.Cert
namespace BookCrossing.K8.Small1.E17
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d20 : E.deadT [] [219, 220, 221, 222, 223, 224, 225, 226, 227, 228] = true := by decide +kernel
theorem d21 : E.deadT [] [229, 230, 231, 232, 233, 234, 236, 238, 239, 240] = true := by decide +kernel
theorem d22 : E.deadT [] [241, 242, 243, 244, 245, 246, 247, 248, 249, 250] = true := by decide +kernel
theorem d23 : E.deadT [] [253, 254, 255, 256, 257, 260, 261, 262, 264, 265] = true := by decide +kernel
end BookCrossing.K8.Small1.E17
