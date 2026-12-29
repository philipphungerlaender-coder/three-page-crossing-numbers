import BookCrossing.K8.Small1.E16.Cert
namespace BookCrossing.K8.Small1.E16
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d32 : E.deadT [(30, 1, 450556049)] [313] = true := by decide +kernel
end BookCrossing.K8.Small1.E16
