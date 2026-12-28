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

theorem v22_32 : E.liveT [r22_36, r22_36m, r22_37] = true := by decide +kernel
theorem v22_33 : E.liveT [r22_37m, r22_38, r22_38m] = true := by decide +kernel
theorem v22_34 : E.liveT [r22_39, r22_39m, r22_40] = true := by decide +kernel
theorem v22_35 : E.liveT [r22_40m, r22_41, r22_41m] = true := by decide +kernel
theorem v22_36 : E.liveT [r22_42, r22_42m, r22_43] = true := by decide +kernel
theorem v22_37 : E.liveT [r22_43m] = true := by decide +kernel
end BookCrossing.K8.Small.E22
