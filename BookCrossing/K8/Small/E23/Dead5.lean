import BookCrossing.K8.Small.E23.Cert
namespace BookCrossing.K8.Small.E23
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d20 : E.deadT [(44, 1, 493499030)] [12, 41, 42, 62, 65, 75, 77, 92, 93, 100] = true := by decide +kernel
theorem d21 : E.deadT [(44, 1, 493499030)] [115, 144, 145, 165, 168, 178, 180, 195, 196, 203] = true := by decide +kernel
theorem d22 : E.deadT [(44, 1, 493499030)] [207, 216] = true := by decide +kernel
end BookCrossing.K8.Small.E23
