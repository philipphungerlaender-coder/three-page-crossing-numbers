import BookCrossing.K8.Small.E31.Cert
import BookCrossing.K8.Small.E31.L31_0
import BookCrossing.K8.Small.E31.L31_1
import BookCrossing.K8.Small.E31.L31_2
import BookCrossing.K8.Small.E31.L31_3
import BookCrossing.K8.Small.E31.L31_4
import BookCrossing.K8.Small.E31.L31_5
import BookCrossing.K8.Small.E31.L31_6
import BookCrossing.K8.Small.E31.L31_7
import BookCrossing.K8.Small.E31.L31_8
import BookCrossing.K8.Small.E31.L31_9
import BookCrossing.K8.Small.E31.L31_10
import BookCrossing.K8.Small.E31.L31_11
import BookCrossing.K8.Small.E31.L31_12
import BookCrossing.K8.Small.E31.L31_13
namespace BookCrossing.K8.Small.E31
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem v31_24 : E.liveT [r31_22, r31_22m] = true := by decide +kernel
theorem v31_25 : E.liveT [r31_23, r31_23m] = true := by decide +kernel
theorem v31_26 : E.liveT [r31_24, r31_24m] = true := by decide +kernel
theorem v31_27 : E.liveT [r31_25, r31_25m] = true := by decide +kernel
theorem v31_28 : E.liveT [r31_26, r31_26m] = true := by decide +kernel
theorem v31_29 : E.liveT [r31_27, r31_28] = true := by decide +kernel
theorem v31_30 : E.liveT [r31_28m, r31_29] = true := by decide +kernel
theorem v31_31 : E.liveT [r31_29m, r31_30, r31_30m] = true := by decide +kernel
end BookCrossing.K8.Small.E31
