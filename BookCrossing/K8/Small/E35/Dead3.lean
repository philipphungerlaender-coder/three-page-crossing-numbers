import BookCrossing.K8.Small.E35.Cert
namespace BookCrossing.K8.Small.E35
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d12 : E.deadT [(64, 1, 501298373), (66, 1, 502473723)] [76, 77, 78, 80, 81, 82, 83, 84, 85, 87] = true := by decide +kernel
theorem d13 : E.deadT [(64, 1, 501298373), (66, 1, 502473723)] [88, 89, 91, 92, 93, 94, 95, 96, 97, 98] = true := by decide +kernel
theorem d14 : E.deadT [(64, 1, 501298373), (66, 1, 502473723)] [99, 101, 102, 111, 113, 114, 116, 117, 122, 123] = true := by decide +kernel
theorem d15 : E.deadT [(64, 1, 501298373), (66, 1, 502473723)] [124, 127, 129, 130, 131, 132, 134, 135, 137, 138] = true := by decide +kernel
end BookCrossing.K8.Small.E35
