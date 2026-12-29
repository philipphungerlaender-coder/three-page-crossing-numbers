import BookCrossing.K8.Small1.E22.Cert
namespace BookCrossing.K8.Small1.E22
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d28 : E.deadT [] [284, 285, 286, 287, 288, 289, 290, 291, 292, 293] = true := by decide +kernel
theorem d29 : E.deadT [] [294, 295, 296, 297, 298, 299, 300, 301, 302, 303] = true := by decide +kernel
theorem d30 : E.deadT [] [304, 305, 306, 307, 308, 309, 310, 311, 312, 313] = true := by decide +kernel
theorem d31 : E.deadT [] [314] = true := by decide +kernel
end BookCrossing.K8.Small1.E22
