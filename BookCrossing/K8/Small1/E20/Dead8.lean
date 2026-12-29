import BookCrossing.K8.Small1.E20.Cert
namespace BookCrossing.K8.Small1.E20
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem d32 : E.deadT [(38, 1, 466704342)] [84, 235, 314] = true := by decide +kernel
end BookCrossing.K8.Small1.E20
