import BookCrossing.K8.Small1.E17.Cert
namespace BookCrossing.K8.Small1.E17
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d0 : E.deadT [] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] = true := by decide +kernel
theorem d1 : E.deadT [] [10, 11, 12, 13, 14, 15, 16, 17, 18, 19] = true := by decide +kernel
theorem d2 : E.deadT [] [20, 21, 22, 23, 24, 25, 26, 27, 28, 29] = true := by decide +kernel
theorem d3 : E.deadT [] [30, 31, 32, 33, 35, 36, 37, 38, 39, 40] = true := by decide +kernel
end BookCrossing.K8.Small1.E17
