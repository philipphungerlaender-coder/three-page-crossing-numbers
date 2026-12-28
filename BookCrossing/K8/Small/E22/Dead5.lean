import BookCrossing.K8.Small.E22.Cert
namespace BookCrossing.K8.Small.E22
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d20 : E.deadT [(42, 1, 489735908)] [182, 184, 185, 187, 188, 189, 190, 191, 193, 194] = true := by decide +kernel
theorem d21 : E.deadT [(42, 1, 489735908)] [195, 196, 197, 198, 200, 202, 203, 205, 207, 208] = true := by decide +kernel
theorem d22 : E.deadT [(42, 1, 489735908)] [212, 213, 215, 216] = true := by decide +kernel
end BookCrossing.K8.Small.E22
