import BookCrossing.K8.Small.E25.Cert
namespace BookCrossing.K8.Small.E25
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d20 : E.deadT [] [208, 209, 210, 211, 212, 213, 214, 215, 216] = true := by decide +kernel
theorem d21 : E.deadT [(48, 1, 498485052)] [12, 41, 42, 75, 115, 144, 145, 178] = true := by decide +kernel
end BookCrossing.K8.Small.E25
