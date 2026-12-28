import BookCrossing.K8.Small.E22.Cert
namespace BookCrossing.K8.Small.E22
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d8 : E.deadT [(42, 1, 489735908)] [1, 4, 5, 6, 9, 12, 13, 18, 19, 20] = true := by decide +kernel
theorem d9 : E.deadT [(42, 1, 489735908)] [21, 22, 23, 28, 30, 31, 32, 33, 34, 35] = true := by decide +kernel
theorem d10 : E.deadT [(42, 1, 489735908)] [36, 38, 40, 41, 42, 43, 45, 46, 48, 51] = true := by decide +kernel
theorem d11 : E.deadT [(42, 1, 489735908)] [53, 54, 56, 57, 60, 61, 62, 63, 64, 65] = true := by decide +kernel
end BookCrossing.K8.Small.E22
