import BookCrossing.K8.Small1.E22.Cert
namespace BookCrossing.K8.Small1.E22
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d32 : E.deadT [(42, 1, 473826799)] [34, 42, 185, 193] = true := by decide +kernel
end BookCrossing.K8.Small1.E22
