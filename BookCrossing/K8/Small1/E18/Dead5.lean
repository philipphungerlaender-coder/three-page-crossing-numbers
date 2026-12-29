import BookCrossing.K8.Small1.E18.Cert
namespace BookCrossing.K8.Small1.E18
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d20 : E.deadT [] [209, 210, 211, 212, 213, 214, 215, 216, 217, 218] = true := by decide +kernel
theorem d21 : E.deadT [] [219, 220, 221, 222, 223, 224, 225, 226, 227, 228] = true := by decide +kernel
theorem d22 : E.deadT [] [229, 230, 231, 232, 233, 234, 235, 236, 238, 239] = true := by decide +kernel
theorem d23 : E.deadT [] [240, 241, 242, 243, 244, 245, 246, 247, 248, 249] = true := by decide +kernel
end BookCrossing.K8.Small1.E18
