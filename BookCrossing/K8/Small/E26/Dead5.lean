import BookCrossing.K8.Small.E26.Cert
namespace BookCrossing.K8.Small.E26
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d20 : E.deadT [] [200, 201, 202, 203, 204, 205, 206, 207, 208, 209] = true := by decide +kernel
theorem d21 : E.deadT [] [210, 211, 212, 213, 214, 215, 216] = true := by decide +kernel
end BookCrossing.K8.Small.E26
