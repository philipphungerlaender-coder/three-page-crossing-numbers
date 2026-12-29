import BookCrossing.K8.Small1.E17.Cert
namespace BookCrossing.K8.Small1.E17
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d28 : E.deadT [] [312] = true := by decide +kernel
theorem d29 : E.deadT [(32, 1, 454094926)] [34, 42, 43, 84, 86, 100, 101, 107, 108, 112] = true := by decide +kernel
theorem d30 : E.deadT [(32, 1, 454094926)] [121, 125, 133, 134, 144, 147, 185, 193, 194, 235] = true := by decide +kernel
theorem d31 : E.deadT [(32, 1, 454094926)] [237, 251, 252, 258, 259, 263, 272, 276, 284, 285] = true := by decide +kernel
end BookCrossing.K8.Small1.E17
