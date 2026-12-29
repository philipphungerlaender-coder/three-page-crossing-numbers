import BookCrossing.K8.Small1.E17.Cert
namespace BookCrossing.K8.Small1.E17
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d32 : E.deadT [(32, 1, 454094926)] [295, 298, 313, 314] = true := by decide +kernel
end BookCrossing.K8.Small1.E17
