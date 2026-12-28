import BookCrossing.K8.Small.E35.Cert
namespace BookCrossing.K8.Small.E35
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d0 : E.deadT [(64, 1, 501298373), (66, 1, 502473723), (68, 1, 503806727)] [0, 1, 2, 3, 4, 5, 6, 7, 9, 12] = true := by decide +kernel
theorem d1 : E.deadT [(64, 1, 501298373), (66, 1, 502473723), (68, 1, 503806727)] [15, 16, 17, 18, 22, 23, 25, 30, 33, 42] = true := by decide +kernel
theorem d2 : E.deadT [(64, 1, 501298373), (66, 1, 502473723), (68, 1, 503806727)] [43, 44, 45, 49, 50, 52, 79, 86, 90, 100] = true := by decide +kernel
theorem d3 : E.deadT [(64, 1, 501298373), (66, 1, 502473723), (68, 1, 503806727)] [103, 104, 105, 106, 107, 108, 109, 110, 112, 115] = true := by decide +kernel
end BookCrossing.K8.Small.E35
