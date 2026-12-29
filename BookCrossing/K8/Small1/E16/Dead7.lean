import BookCrossing.K8.Small1.E16.Cert
namespace BookCrossing.K8.Small1.E16
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d28 : E.deadT [] [300, 301, 302, 303, 304, 305, 306, 307, 308, 309] = true := by decide +kernel
theorem d29 : E.deadT [] [310, 311, 312, 314] = true := by decide +kernel
theorem d30 : E.deadT [(30, 1, 450556049)] [34, 43, 86, 100, 101, 108, 112, 125, 133, 144] = true := by decide +kernel
theorem d31 : E.deadT [(30, 1, 450556049)] [185, 194, 237, 251, 252, 259, 263, 276, 284, 295] = true := by decide +kernel
end BookCrossing.K8.Small1.E16
