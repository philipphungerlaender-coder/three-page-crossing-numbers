import BookCrossing.K8.Small.E35.Cert
namespace BookCrossing.K8.Small.E35
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d20 : E.deadT [(64, 1, 501298373), (66, 1, 502473723)] [187, 188, 190, 191, 192, 194, 195, 196, 197, 198] = true := by decide +kernel
theorem d21 : E.deadT [(64, 1, 501298373), (66, 1, 502473723)] [199, 200, 201, 202, 204, 205, 207, 208, 210, 211] = true := by decide +kernel
theorem d22 : E.deadT [(64, 1, 501298373), (66, 1, 502473723)] [212, 214, 215] = true := by decide +kernel
end BookCrossing.K8.Small.E35
