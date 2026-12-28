import BookCrossing.K8.Small.E22.Cert
namespace BookCrossing.K8.Small.E22
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d0 : E.deadT [] [0, 2, 3, 7, 8, 10, 11, 14, 15, 16] = true := by decide +kernel
theorem d1 : E.deadT [] [17, 24, 25, 26, 27, 29, 37, 39, 44, 47] = true := by decide +kernel
theorem d2 : E.deadT [] [49, 50, 52, 55, 58, 59, 66, 73, 80, 83] = true := by decide +kernel
theorem d3 : E.deadT [] [89, 96, 98, 101, 103, 105, 106, 110, 111, 113] = true := by decide +kernel
end BookCrossing.K8.Small.E22
