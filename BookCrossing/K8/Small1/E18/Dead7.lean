import BookCrossing.K8.Small1.E18.Cert
namespace BookCrossing.K8.Small1.E18
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d28 : E.deadT [] [296, 297, 298, 299, 300, 301, 302, 303, 304, 305] = true := by decide +kernel
theorem d29 : E.deadT [] [306, 307, 308, 309, 310, 311, 312, 313, 314] = true := by decide +kernel
theorem d30 : E.deadT [(34, 1, 459568215)] [34, 86, 100, 101, 108, 125, 133, 144, 185, 237] = true := by decide +kernel
theorem d31 : E.deadT [(34, 1, 459568215)] [251, 252, 259, 276, 284, 295] = true := by decide +kernel
end BookCrossing.K8.Small1.E18
