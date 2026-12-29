import BookCrossing.K8.Small1.E21.Cert
namespace BookCrossing.K8.Small1.E21
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d20 : E.deadT [] [207, 208, 209, 210, 211, 212, 213, 214, 215, 216] = true := by decide +kernel
theorem d21 : E.deadT [] [217, 218, 219, 220, 221, 222, 223, 224, 225, 226] = true := by decide +kernel
theorem d22 : E.deadT [] [227, 228, 229, 230, 231, 232, 233, 234, 235, 236] = true := by decide +kernel
theorem d23 : E.deadT [] [238, 239, 240, 241, 242, 243, 244, 245, 246, 247] = true := by decide +kernel
end BookCrossing.K8.Small1.E21
