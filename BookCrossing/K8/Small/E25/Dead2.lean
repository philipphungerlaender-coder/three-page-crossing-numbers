import BookCrossing.K8.Small.E25.Cert
namespace BookCrossing.K8.Small.E25
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d8 : E.deadT [] [84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = true := by decide +kernel
theorem d9 : E.deadT [] [94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = true := by decide +kernel
theorem d10 : E.deadT [] [104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = true := by decide +kernel
theorem d11 : E.deadT [] [114, 116, 117, 118, 119, 120, 121, 122, 123, 124] = true := by decide +kernel
end BookCrossing.K8.Small.E25
