import BookCrossing.K8.Data
import BookCrossing.K8.Short
import BookCrossing.Cyclic.WNear
/-! A type that is not optimal has positive slack with itself; the last three a-vertices are on the pages 0, 0, 1. -/
namespace BookCrossing.K8
open BookCrossing.Cyclic
set_option Elab.async false
theorem e001_00 : allI (Q8.diagT (reps.map Prod.fst)) 3 243 = true := by decide +kernel
theorem e001_01 : allI (Q8.diagT (reps.map Prod.fst)) 3 270 = true := by decide +kernel
theorem e001_02 : allI (Q8.diagT (reps.map Prod.fst)) 3 297 = true := by decide +kernel
theorem e001_0 : allI (Q8.diagT (reps.map Prod.fst)) 4 243 = true := allI_join e001_00 e001_01 e001_02
theorem e001_10 : allI (Q8.diagT (reps.map Prod.fst)) 3 324 = true := by decide +kernel
theorem e001_11 : allI (Q8.diagT (reps.map Prod.fst)) 3 351 = true := by decide +kernel
theorem e001_12 : allI (Q8.diagT (reps.map Prod.fst)) 3 378 = true := by decide +kernel
theorem e001_1 : allI (Q8.diagT (reps.map Prod.fst)) 4 324 = true := allI_join e001_10 e001_11 e001_12
theorem e001_20 : allI (Q8.diagT (reps.map Prod.fst)) 3 405 = true := by decide +kernel
theorem e001_21 : allI (Q8.diagT (reps.map Prod.fst)) 3 432 = true := by decide +kernel
theorem e001_22 : allI (Q8.diagT (reps.map Prod.fst)) 3 459 = true := by decide +kernel
theorem e001_2 : allI (Q8.diagT (reps.map Prod.fst)) 4 405 = true := allI_join e001_20 e001_21 e001_22
theorem diag_001 : allI (Q8.diagT (reps.map Prod.fst)) 5 243 = true := allI_join e001_0 e001_1 e001_2
end BookCrossing.K8
