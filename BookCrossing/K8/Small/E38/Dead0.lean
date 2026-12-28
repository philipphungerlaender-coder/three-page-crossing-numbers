import BookCrossing.K8.Small.E38.Cert
namespace BookCrossing.K8.Small.E38
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d0 : E.deadT [(70, 1, 505997538), (72, 1, 506996717), (74, 1, 508050463)] [0, 1, 2, 3, 4, 5, 6, 7, 9, 12] = true := by decide +kernel
theorem d1 : E.deadT [(70, 1, 505997538), (72, 1, 506996717), (74, 1, 508050463)] [15, 16, 17, 18, 19, 20, 22, 23, 25, 30] = true := by decide +kernel
theorem d2 : E.deadT [(70, 1, 505997538), (72, 1, 506996717), (74, 1, 508050463)] [32, 33, 41, 42, 43, 44, 45, 49, 50, 52] = true := by decide +kernel
theorem d3 : E.deadT [(70, 1, 505997538), (72, 1, 506996717), (74, 1, 508050463)] [78, 79, 86, 90, 98, 100, 103, 104, 105, 106] = true := by decide +kernel
end BookCrossing.K8.Small.E38
