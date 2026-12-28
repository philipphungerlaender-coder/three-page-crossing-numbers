import BookCrossing.K8.Small.E38.Cert
namespace BookCrossing.K8.Small.E38
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d12 : E.deadT [(70, 1, 505997538), (72, 1, 506996717)] [70, 71, 72, 73, 74, 75, 76, 77, 80, 81] = true := by decide +kernel
theorem d13 : E.deadT [(70, 1, 505997538), (72, 1, 506996717)] [82, 83, 84, 85, 87, 88, 89, 91, 92, 93] = true := by decide +kernel
theorem d14 : E.deadT [(70, 1, 505997538), (72, 1, 506996717)] [94, 95, 96, 97, 99, 101, 102, 111, 113, 114] = true := by decide +kernel
theorem d15 : E.deadT [(70, 1, 505997538), (72, 1, 506996717)] [116, 117, 124, 127, 129, 130, 131, 132, 134, 137] = true := by decide +kernel
end BookCrossing.K8.Small.E38
