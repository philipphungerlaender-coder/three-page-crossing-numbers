import BookCrossing.K8.Small1.E22.Cert
namespace BookCrossing.K8.Small1.E22
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d24 : E.deadT [] [244, 245, 246, 247, 248, 249, 250, 251, 252, 253] = true := by decide +kernel
theorem d25 : E.deadT [] [254, 255, 256, 257, 258, 259, 260, 261, 262, 263] = true := by decide +kernel
theorem d26 : E.deadT [] [264, 265, 266, 267, 268, 269, 270, 271, 272, 273] = true := by decide +kernel
theorem d27 : E.deadT [] [274, 275, 276, 277, 278, 279, 280, 281, 282, 283] = true := by decide +kernel
end BookCrossing.K8.Small1.E22
