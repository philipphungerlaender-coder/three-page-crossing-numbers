import BookCrossing.K8.Small.E38.Cert
namespace BookCrossing.K8.Small.E38
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d16 : E.deadT [(70, 1, 505997538), (72, 1, 506996717)] [138, 139, 140, 141, 142, 143, 149, 150, 151, 154] = true := by decide +kernel
theorem d17 : E.deadT [(70, 1, 505997538), (72, 1, 506996717)] [156, 157, 158, 159, 160, 161, 162, 163, 164, 165] = true := by decide +kernel
theorem d18 : E.deadT [(70, 1, 505997538), (72, 1, 506996717)] [166, 167, 168, 169, 170, 171, 172, 173, 174, 175] = true := by decide +kernel
theorem d19 : E.deadT [(70, 1, 505997538), (72, 1, 506996717)] [176, 177, 178, 179, 180, 183, 184, 185, 186, 187] = true := by decide +kernel
end BookCrossing.K8.Small.E38
