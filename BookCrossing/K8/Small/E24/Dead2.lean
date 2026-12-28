import BookCrossing.K8.Small.E24.Cert
namespace BookCrossing.K8.Small.E24
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d8 : E.deadT [] [85, 86, 87, 88, 89, 90, 91, 93, 94, 95] = true := by decide +kernel
theorem d9 : E.deadT [] [96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = true := by decide +kernel
theorem d10 : E.deadT [] [106, 107, 108, 109, 110, 111, 112, 113, 114, 116] = true := by decide +kernel
theorem d11 : E.deadT [] [117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = true := by decide +kernel
end BookCrossing.K8.Small.E24
