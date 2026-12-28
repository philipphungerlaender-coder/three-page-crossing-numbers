import BookCrossing.K8.Small.E38.Cert
namespace BookCrossing.K8.Small.E38
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d8 : E.deadT [(70, 1, 505997538), (72, 1, 506996717)] [8, 10, 11, 13, 14, 21, 24, 26, 27, 28] = true := by decide +kernel
theorem d9 : E.deadT [(70, 1, 505997538), (72, 1, 506996717)] [29, 31, 34, 35, 36, 37, 38, 39, 40, 46] = true := by decide +kernel
theorem d10 : E.deadT [(70, 1, 505997538), (72, 1, 506996717)] [47, 48, 51, 53, 54, 55, 56, 57, 58, 59] = true := by decide +kernel
theorem d11 : E.deadT [(70, 1, 505997538), (72, 1, 506996717)] [60, 61, 62, 63, 64, 65, 66, 67, 68, 69] = true := by decide +kernel
end BookCrossing.K8.Small.E38
