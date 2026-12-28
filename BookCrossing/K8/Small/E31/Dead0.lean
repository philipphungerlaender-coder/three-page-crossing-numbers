import BookCrossing.K8.Small.E31.Cert
namespace BookCrossing.K8.Small.E31
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d0 : E.deadT [(58, 1, 498202396), (60, 1, 499668048)] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] = true := by decide +kernel
theorem d1 : E.deadT [(58, 1, 498202396), (60, 1, 499668048)] [10, 12, 15, 16, 17, 18, 19, 20, 22, 23] = true := by decide +kernel
theorem d2 : E.deadT [(58, 1, 498202396), (60, 1, 499668048)] [24, 25, 27, 28, 30, 32, 33, 40, 41, 42] = true := by decide +kernel
theorem d3 : E.deadT [(58, 1, 498202396), (60, 1, 499668048)] [43, 44, 45, 46, 48, 50, 51, 52, 54, 56] = true := by decide +kernel
end BookCrossing.K8.Small.E31
