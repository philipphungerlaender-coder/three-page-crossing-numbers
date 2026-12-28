import BookCrossing.K8.Small.E28.Cert
namespace BookCrossing.K8.Small.E28
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d20 : E.deadT [] [211, 212, 214, 215] = true := by decide +kernel
theorem d21 : E.deadT [(52, 1, 503267047)] [12, 41, 42, 65, 75, 92, 115, 144, 145, 168] = true := by decide +kernel
theorem d22 : E.deadT [(52, 1, 503267047)] [178, 195] = true := by decide +kernel
theorem d23 : E.deadT [(52, 1, 503267047), (54, 1, 505126408)] [216] = true := by decide +kernel
end BookCrossing.K8.Small.E28
