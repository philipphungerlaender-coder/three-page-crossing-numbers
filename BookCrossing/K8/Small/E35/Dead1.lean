import BookCrossing.K8.Small.E35.Cert
namespace BookCrossing.K8.Small.E35
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d4 : E.deadT [(64, 1, 501298373), (66, 1, 502473723), (68, 1, 503806727)] [118, 119, 120, 121, 125, 126, 128, 133, 136, 145] = true := by decide +kernel
theorem d5 : E.deadT [(64, 1, 501298373), (66, 1, 502473723), (68, 1, 503806727)] [146, 147, 148, 152, 153, 155, 182, 189, 193, 203] = true := by decide +kernel
theorem d6 : E.deadT [(64, 1, 501298373), (66, 1, 502473723), (68, 1, 503806727)] [206, 209, 213, 216] = true := by decide +kernel
theorem d7 : E.deadT [(64, 1, 501298373), (66, 1, 502473723)] [8, 10, 11, 13, 14, 19, 20, 21, 24, 26] = true := by decide +kernel
end BookCrossing.K8.Small.E35
