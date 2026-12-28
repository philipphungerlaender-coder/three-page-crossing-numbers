import BookCrossing.K8.Small.E38.Cert
namespace BookCrossing.K8.Small.E38
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d20 : E.deadT [(70, 1, 505997538), (72, 1, 506996717)] [188, 190, 191, 192, 194, 195, 196, 197, 198, 199] = true := by decide +kernel
theorem d21 : E.deadT [(70, 1, 505997538), (72, 1, 506996717)] [200, 202, 204, 205, 207, 208, 210, 211, 212, 214] = true := by decide +kernel
theorem d22 : E.deadT [(70, 1, 505997538), (72, 1, 506996717)] [215] = true := by decide +kernel
end BookCrossing.K8.Small.E38
