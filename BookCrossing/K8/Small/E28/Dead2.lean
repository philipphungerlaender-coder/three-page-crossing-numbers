import BookCrossing.K8.Small.E28.Cert
namespace BookCrossing.K8.Small.E28
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d8 : E.deadT [] [72, 73, 74, 76, 77, 78, 79, 80, 81, 82] = true := by decide +kernel
theorem d9 : E.deadT [] [83, 85, 86, 87, 88, 89, 90, 91, 93, 94] = true := by decide +kernel
theorem d10 : E.deadT [] [95, 96, 97, 98, 99, 100, 101, 102, 106, 110] = true := by decide +kernel
theorem d11 : E.deadT [] [111, 112, 113, 114, 116, 117, 118, 120, 121, 122] = true := by decide +kernel
end BookCrossing.K8.Small.E28
