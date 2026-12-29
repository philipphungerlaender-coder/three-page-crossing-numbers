import BookCrossing.K8.Small1.E20.Cert
namespace BookCrossing.K8.Small1.E20
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d8 : E.deadT [] [80, 81, 82, 83, 85, 86, 87, 88, 89, 90] = true := by decide +kernel
theorem d9 : E.deadT [] [91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = true := by decide +kernel
theorem d10 : E.deadT [] [101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = true := by decide +kernel
theorem d11 : E.deadT [] [111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = true := by decide +kernel
end BookCrossing.K8.Small1.E20
