import BookCrossing.K8.Small1.E19.Cert
namespace BookCrossing.K8.Small1.E19
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d32 : E.deadT [(36, 1, 463781576)] [84, 235] = true := by decide +kernel
end BookCrossing.K8.Small1.E19
