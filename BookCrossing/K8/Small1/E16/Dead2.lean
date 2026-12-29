import BookCrossing.K8.Small1.E16.Cert
namespace BookCrossing.K8.Small1.E16
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d8 : E.deadT [] [82, 83, 84, 85, 87, 88, 89, 90, 91, 92] = true := by decide +kernel
theorem d9 : E.deadT [] [93, 94, 95, 96, 97, 98, 99, 102, 103, 104] = true := by decide +kernel
theorem d10 : E.deadT [] [105, 106, 107, 109, 110, 111, 113, 114, 115, 116] = true := by decide +kernel
theorem d11 : E.deadT [] [117, 118, 119, 120, 121, 122, 123, 124, 126, 127] = true := by decide +kernel
end BookCrossing.K8.Small1.E16
