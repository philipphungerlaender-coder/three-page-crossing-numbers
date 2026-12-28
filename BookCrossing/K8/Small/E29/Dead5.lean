import BookCrossing.K8.Small.E29.Cert
namespace BookCrossing.K8.Small.E29
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d20 : E.deadT [] [210, 211, 212, 213, 214, 215] = true := by decide +kernel
theorem d21 : E.deadT [(56, 1, 506817367)] [12, 41, 42, 75, 92, 115, 144, 145, 178, 195] = true := by decide +kernel
theorem d22 : E.deadT [(56, 1, 506817367)] [216] = true := by decide +kernel
end BookCrossing.K8.Small.E29
