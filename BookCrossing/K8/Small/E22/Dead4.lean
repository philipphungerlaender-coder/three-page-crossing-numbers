import BookCrossing.K8.Small.E22.Cert
namespace BookCrossing.K8.Small.E22
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d16 : E.deadT [(42, 1, 489735908)] [125, 126, 131, 133, 134, 135, 136, 137, 138, 139] = true := by decide +kernel
theorem d17 : E.deadT [(42, 1, 489735908)] [141, 143, 144, 145, 146, 148, 149, 151, 154, 156] = true := by decide +kernel
theorem d18 : E.deadT [(42, 1, 489735908)] [157, 159, 160, 163, 164, 165, 166, 167, 168, 170] = true := by decide +kernel
theorem d19 : E.deadT [(42, 1, 489735908)] [171, 172, 173, 174, 175, 177, 178, 179, 180, 181] = true := by decide +kernel
end BookCrossing.K8.Small.E22
