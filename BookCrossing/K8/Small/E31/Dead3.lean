import BookCrossing.K8.Small.E31.Cert
namespace BookCrossing.K8.Small.E31
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d12 : E.deadT [(58, 1, 498202396)] [11, 13, 14, 21, 26, 29, 31, 34, 35, 36] = true := by decide +kernel
theorem d13 : E.deadT [(58, 1, 498202396)] [37, 38, 39, 47, 53, 55, 57, 58, 59, 60] = true := by decide +kernel
theorem d14 : E.deadT [(58, 1, 498202396)] [61, 62, 63, 66, 67, 68, 70, 73, 74, 77] = true := by decide +kernel
theorem d15 : E.deadT [(58, 1, 498202396)] [78, 80, 81, 85, 87, 88, 89, 93, 94, 96] = true := by decide +kernel
end BookCrossing.K8.Small.E31
