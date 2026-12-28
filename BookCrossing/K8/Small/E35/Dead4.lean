import BookCrossing.K8.Small.E35.Cert
namespace BookCrossing.K8.Small.E35
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d16 : E.deadT [(64, 1, 501298373), (66, 1, 502473723)] [139, 140, 141, 142, 143, 144, 149, 150, 151, 154] = true := by decide +kernel
theorem d17 : E.deadT [(64, 1, 501298373), (66, 1, 502473723)] [156, 157, 158, 159, 160, 161, 162, 163, 164, 165] = true := by decide +kernel
theorem d18 : E.deadT [(64, 1, 501298373), (66, 1, 502473723)] [166, 167, 168, 169, 170, 171, 172, 173, 174, 175] = true := by decide +kernel
theorem d19 : E.deadT [(64, 1, 501298373), (66, 1, 502473723)] [176, 177, 178, 179, 180, 181, 183, 184, 185, 186] = true := by decide +kernel
end BookCrossing.K8.Small.E35
