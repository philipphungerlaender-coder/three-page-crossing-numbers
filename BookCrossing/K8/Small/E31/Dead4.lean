import BookCrossing.K8.Small.E31.Cert
namespace BookCrossing.K8.Small.E31
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d16 : E.deadT [(58, 1, 498202396)] [97, 98, 99, 101, 102, 114, 116, 117, 124, 129] = true := by decide +kernel
theorem d17 : E.deadT [(58, 1, 498202396)] [132, 134, 137, 138, 139, 140, 141, 142, 150, 156] = true := by decide +kernel
theorem d18 : E.deadT [(58, 1, 498202396)] [158, 160, 161, 162, 163, 164, 165, 166, 169, 170] = true := by decide +kernel
theorem d19 : E.deadT [(58, 1, 498202396)] [171, 173, 176, 177, 180, 181, 183, 184, 188, 190] = true := by decide +kernel
end BookCrossing.K8.Small.E31
