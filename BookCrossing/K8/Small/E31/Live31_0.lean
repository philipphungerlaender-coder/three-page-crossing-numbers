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

theorem v31_0 : E.liveT [r31_0] = true := by decide +kernel
theorem v31_1 : E.liveT [r31_0m] = true := by decide +kernel
theorem v31_2 : E.liveT [r31_1] = true := by decide +kernel
theorem v31_3 : E.liveT [r31_1m] = true := by decide +kernel
theorem v31_4 : E.liveT [r31_2] = true := by decide +kernel
theorem v31_5 : E.liveT [r31_2m] = true := by decide +kernel
theorem v31_6 : E.liveT [r31_3] = true := by decide +kernel
theorem v31_7 : E.liveT [r31_4, r31_5] = true := by decide +kernel
end BookCrossing.K8.Small.E31
