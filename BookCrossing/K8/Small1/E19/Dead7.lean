import BookCrossing.K8.Small1.E19.Cert
namespace BookCrossing.K8.Small1.E19
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d28 : E.deadT [] [282, 283, 284, 285, 286, 287, 288, 289, 290, 291] = true := by decide +kernel
theorem d29 : E.deadT [] [292, 293, 294, 295, 296, 297, 298, 299, 300, 301] = true := by decide +kernel
theorem d30 : E.deadT [] [302, 303, 304, 305, 306, 307, 308, 309, 310, 311] = true := by decide +kernel
theorem d31 : E.deadT [] [312, 313, 314] = true := by decide +kernel
end BookCrossing.K8.Small1.E19
