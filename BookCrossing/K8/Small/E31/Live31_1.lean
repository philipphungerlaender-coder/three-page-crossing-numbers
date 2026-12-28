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

theorem v31_8 : E.liveT [r31_5m, r31_6] = true := by decide +kernel
theorem v31_9 : E.liveT [r31_6m] = true := by decide +kernel
theorem v31_10 : E.liveT [r31_7, r31_7m] = true := by decide +kernel
theorem v31_11 : E.liveT [r31_8, r31_8m] = true := by decide +kernel
theorem v31_12 : E.liveT [r31_9, r31_9m] = true := by decide +kernel
theorem v31_13 : E.liveT [r31_10, r31_10m] = true := by decide +kernel
theorem v31_14 : E.liveT [r31_11, r31_11m] = true := by decide +kernel
theorem v31_15 : E.liveT [r31_12, r31_12m] = true := by decide +kernel
end BookCrossing.K8.Small.E31
