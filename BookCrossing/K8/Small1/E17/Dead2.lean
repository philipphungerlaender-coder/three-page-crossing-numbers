import BookCrossing.K8.Small1.E17.Cert
namespace BookCrossing.K8.Small1.E17
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d8 : E.deadT [] [83, 85, 87, 88, 89, 90, 91, 92, 93, 94] = true := by decide +kernel
theorem d9 : E.deadT [] [95, 96, 97, 98, 99, 102, 103, 104, 105, 106] = true := by decide +kernel
theorem d10 : E.deadT [] [109, 110, 111, 113, 114, 115, 116, 117, 118, 119] = true := by decide +kernel
theorem d11 : E.deadT [] [120, 122, 123, 124, 126, 127, 128, 129, 130, 131] = true := by decide +kernel
end BookCrossing.K8.Small1.E17
