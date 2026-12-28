import BookCrossing.K8.Small.E22.Cert
import BookCrossing.K8.Small.E22.L22_0
import BookCrossing.K8.Small.E22.L22_1
import BookCrossing.K8.Small.E22.L22_2
import BookCrossing.K8.Small.E22.L22_3
import BookCrossing.K8.Small.E22.L22_4
import BookCrossing.K8.Small.E22.L22_5
import BookCrossing.K8.Small.E22.L22_6
import BookCrossing.K8.Small.E22.L22_7
import BookCrossing.K8.Small.E22.L22_8
import BookCrossing.K8.Small.E22.L22_9
import BookCrossing.K8.Small.E22.L22_10
namespace BookCrossing.K8.Small.E22
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem v22_0 : E.liveT [r22_0] = true := by decide +kernel
theorem v22_1 : E.liveT [r22_1] = true := by decide +kernel
theorem v22_2 : E.liveT [r22_1m] = true := by decide +kernel
theorem v22_3 : E.liveT [r22_2] = true := by decide +kernel
theorem v22_4 : E.liveT [r22_2m] = true := by decide +kernel
theorem v22_5 : E.liveT [r22_3] = true := by decide +kernel
theorem v22_6 : E.liveT [r22_3m, r22_4] = true := by decide +kernel
theorem v22_7 : E.liveT [r22_4m, r22_5] = true := by decide +kernel
end BookCrossing.K8.Small.E22
