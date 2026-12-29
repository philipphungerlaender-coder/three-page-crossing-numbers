import BookCrossing.K8.Small1.E16.Cert
namespace BookCrossing.K8.Small1.E16
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d24 : E.deadT [] [255, 256, 257, 258, 260, 261, 262, 264, 265, 266] = true := by decide +kernel
theorem d25 : E.deadT [] [267, 268, 269, 270, 271, 272, 273, 274, 275, 277] = true := by decide +kernel
theorem d26 : E.deadT [] [278, 279, 280, 281, 282, 283, 285, 286, 287, 288] = true := by decide +kernel
theorem d27 : E.deadT [] [289, 290, 291, 292, 293, 294, 296, 297, 298, 299] = true := by decide +kernel
end BookCrossing.K8.Small1.E16
