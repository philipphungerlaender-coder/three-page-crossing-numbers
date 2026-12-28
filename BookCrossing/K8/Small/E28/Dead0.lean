import BookCrossing.K8.Small.E28.Cert
namespace BookCrossing.K8.Small.E28
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d0 : E.deadT [(54, 1, 505126408)] [0, 1, 2, 4, 5, 6, 16, 43, 84, 103] = true := by decide +kernel
theorem d1 : E.deadT [(54, 1, 505126408)] [104, 105, 107, 108, 109, 119, 146, 187, 206, 213] = true := by decide +kernel
theorem d2 : E.deadT [] [3, 7, 8, 9, 10, 11, 13, 14, 15, 17] = true := by decide +kernel
theorem d3 : E.deadT [] [18, 19, 20, 21, 22, 23, 24, 25, 26, 27] = true := by decide +kernel
end BookCrossing.K8.Small.E28
