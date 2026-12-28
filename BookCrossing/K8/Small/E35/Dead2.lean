import BookCrossing.K8.Small.E35.Cert
namespace BookCrossing.K8.Small.E35
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d8 : E.deadT [(64, 1, 501298373), (66, 1, 502473723)] [27, 28, 29, 31, 32, 34, 35, 36, 37, 38] = true := by decide +kernel
theorem d9 : E.deadT [(64, 1, 501298373), (66, 1, 502473723)] [39, 40, 41, 46, 47, 48, 51, 53, 54, 55] = true := by decide +kernel
theorem d10 : E.deadT [(64, 1, 501298373), (66, 1, 502473723)] [56, 57, 58, 59, 60, 61, 62, 63, 64, 65] = true := by decide +kernel
theorem d11 : E.deadT [(64, 1, 501298373), (66, 1, 502473723)] [66, 67, 68, 69, 70, 71, 72, 73, 74, 75] = true := by decide +kernel
end BookCrossing.K8.Small.E35
