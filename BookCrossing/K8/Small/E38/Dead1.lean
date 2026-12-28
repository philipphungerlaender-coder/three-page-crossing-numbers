import BookCrossing.K8.Small.E38.Cert
namespace BookCrossing.K8.Small.E38
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d4 : E.deadT [(70, 1, 505997538), (72, 1, 506996717), (74, 1, 508050463)] [107, 108, 109, 110, 112, 115, 118, 119, 120, 121] = true := by decide +kernel
theorem d5 : E.deadT [(70, 1, 505997538), (72, 1, 506996717), (74, 1, 508050463)] [122, 123, 125, 126, 128, 133, 135, 136, 144, 145] = true := by decide +kernel
theorem d6 : E.deadT [(70, 1, 505997538), (72, 1, 506996717), (74, 1, 508050463)] [146, 147, 148, 152, 153, 155, 181, 182, 189, 193] = true := by decide +kernel
theorem d7 : E.deadT [(70, 1, 505997538), (72, 1, 506996717), (74, 1, 508050463)] [201, 203, 206, 209, 213, 216] = true := by decide +kernel
end BookCrossing.K8.Small.E38
