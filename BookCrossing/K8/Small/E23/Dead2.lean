import BookCrossing.K8.Small.E23.Cert
namespace BookCrossing.K8.Small.E23
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d8 : E.deadT [] [87, 88, 89, 90, 91, 94, 95, 96, 97, 98] = true := by decide +kernel
theorem d9 : E.deadT [] [99, 101, 102, 103, 104, 105, 106, 107, 108, 109] = true := by decide +kernel
theorem d10 : E.deadT [] [110, 111, 112, 113, 114, 116, 117, 118, 119, 120] = true := by decide +kernel
theorem d11 : E.deadT [] [121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = true := by decide +kernel
end BookCrossing.K8.Small.E23
