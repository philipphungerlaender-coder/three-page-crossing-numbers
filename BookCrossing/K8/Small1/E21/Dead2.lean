import BookCrossing.K8.Small1.E21.Cert
namespace BookCrossing.K8.Small1.E21
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d8 : E.deadT [] [82, 83, 84, 85, 87, 88, 89, 90, 91, 92] = true := by decide +kernel
theorem d9 : E.deadT [] [93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = true := by decide +kernel
theorem d10 : E.deadT [] [103, 104, 105, 106, 107, 109, 110, 111, 112, 113] = true := by decide +kernel
theorem d11 : E.deadT [] [114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = true := by decide +kernel
end BookCrossing.K8.Small1.E21
