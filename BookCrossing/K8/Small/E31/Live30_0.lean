import BookCrossing.K8.Small.E31.Cert
import BookCrossing.K8.Small.E31.L30_0
namespace BookCrossing.K8.Small.E31
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem v30_0 : E.liveT [r30_0, r30_1] = true := by decide +kernel
theorem v30_1 : E.liveT [r30_1m] = true := by decide +kernel
end BookCrossing.K8.Small.E31
