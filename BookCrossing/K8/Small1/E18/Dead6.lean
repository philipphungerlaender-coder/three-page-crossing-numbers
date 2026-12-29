import BookCrossing.K8.Small1.E18.Cert
namespace BookCrossing.K8.Small1.E18
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d24 : E.deadT [] [250, 253, 254, 255, 256, 257, 258, 260, 261, 262] = true := by decide +kernel
theorem d25 : E.deadT [] [263, 264, 265, 266, 267, 268, 269, 270, 271, 272] = true := by decide +kernel
theorem d26 : E.deadT [] [273, 274, 275, 277, 278, 279, 280, 281, 282, 283] = true := by decide +kernel
theorem d27 : E.deadT [] [285, 286, 287, 288, 289, 290, 291, 292, 293, 294] = true := by decide +kernel
end BookCrossing.K8.Small1.E18
