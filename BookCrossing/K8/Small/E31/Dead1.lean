import BookCrossing.K8.Small.E31.Cert
namespace BookCrossing.K8.Small.E31
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d4 : E.deadT [(58, 1, 498202396), (60, 1, 499668048)] [64, 65, 69, 71, 72, 75, 76, 79, 82, 83] = true := by decide +kernel
theorem d5 : E.deadT [(58, 1, 498202396), (60, 1, 499668048)] [84, 86, 90, 91, 92, 95, 100, 103, 104, 105] = true := by decide +kernel
theorem d6 : E.deadT [(58, 1, 498202396), (60, 1, 499668048)] [106, 107, 108, 109, 110, 111, 112, 113, 115, 118] = true := by decide +kernel
theorem d7 : E.deadT [(58, 1, 498202396), (60, 1, 499668048)] [119, 120, 121, 122, 123, 125, 126, 127, 128, 130] = true := by decide +kernel
end BookCrossing.K8.Small.E31
