import BookCrossing.K8.Small.E32.Cert
namespace BookCrossing.K8.Small.E32
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d20 : E.deadT [] [206, 207, 208, 209, 210, 211, 212, 213, 214, 215] = true := by decide +kernel
theorem d21 : E.deadT [(62, 1, 501502371)] [42, 75, 92, 145, 178, 195, 216] = true := by decide +kernel
end BookCrossing.K8.Small.E32
