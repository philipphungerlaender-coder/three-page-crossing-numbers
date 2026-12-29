import BookCrossing.K8.Small1.E21.Cert
namespace BookCrossing.K8.Small1.E21
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d28 : E.deadT [] [290, 291, 292, 293, 294, 295, 296, 297, 298, 299] = true := by decide +kernel
theorem d29 : E.deadT [] [300, 301, 302, 303, 304, 305, 306, 307, 308, 309] = true := by decide +kernel
theorem d30 : E.deadT [] [310, 311, 312, 313, 314] = true := by decide +kernel
theorem d31 : E.deadT [(40, 1, 471302058)] [34, 42, 86, 108, 133, 185, 193, 237, 259, 284] = true := by decide +kernel
end BookCrossing.K8.Small1.E21
