import BookCrossing.K8.Small.E22.Cert
namespace BookCrossing.K8.Small.E22
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d12 : E.deadT [(42, 1, 489735908)] [67, 68, 69, 70, 71, 72, 74, 75, 76, 77] = true := by decide +kernel
theorem d13 : E.deadT [(42, 1, 489735908)] [78, 79, 81, 82, 84, 85, 86, 87, 88, 90] = true := by decide +kernel
theorem d14 : E.deadT [(42, 1, 489735908)] [91, 92, 93, 94, 95, 97, 99, 100, 102, 104] = true := by decide +kernel
theorem d15 : E.deadT [(42, 1, 489735908)] [107, 108, 109, 112, 115, 116, 121, 122, 123, 124] = true := by decide +kernel
end BookCrossing.K8.Small.E22
