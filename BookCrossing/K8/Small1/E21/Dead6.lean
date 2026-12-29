import BookCrossing.K8.Small1.E21.Cert
namespace BookCrossing.K8.Small1.E21
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d24 : E.deadT [] [248, 249, 250, 251, 252, 253, 254, 255, 256, 257] = true := by decide +kernel
theorem d25 : E.deadT [] [258, 260, 261, 262, 263, 264, 265, 266, 267, 268] = true := by decide +kernel
theorem d26 : E.deadT [] [269, 270, 271, 272, 273, 274, 275, 276, 277, 278] = true := by decide +kernel
theorem d27 : E.deadT [] [279, 280, 281, 282, 283, 285, 286, 287, 288, 289] = true := by decide +kernel
end BookCrossing.K8.Small1.E21
