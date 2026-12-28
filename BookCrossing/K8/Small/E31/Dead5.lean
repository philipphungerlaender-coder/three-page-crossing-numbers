import BookCrossing.K8.Small.E31.Cert
namespace BookCrossing.K8.Small.E31
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d20 : E.deadT [(58, 1, 498202396)] [191, 192, 196, 197, 199, 200, 201, 202, 204, 205] = true := by decide +kernel
theorem d21 : E.deadT [(58, 1, 498202396)] [208, 210, 211, 212, 214, 215] = true := by decide +kernel
theorem d22 : E.deadT [(60, 1, 499668048)] [49, 152, 209] = true := by decide +kernel
end BookCrossing.K8.Small.E31
