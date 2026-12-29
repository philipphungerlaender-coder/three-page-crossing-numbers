import BookCrossing.K8.Small1.E17.Cert
namespace BookCrossing.K8.Small1.E17
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d24 : E.deadT [] [266, 267, 268, 269, 270, 271, 273, 274, 275, 277] = true := by decide +kernel
theorem d25 : E.deadT [] [278, 279, 280, 281, 282, 283, 286, 287, 288, 289] = true := by decide +kernel
theorem d26 : E.deadT [] [290, 291, 292, 293, 294, 296, 297, 299, 300, 301] = true := by decide +kernel
theorem d27 : E.deadT [] [302, 303, 304, 305, 306, 307, 308, 309, 310, 311] = true := by decide +kernel
end BookCrossing.K8.Small1.E17
