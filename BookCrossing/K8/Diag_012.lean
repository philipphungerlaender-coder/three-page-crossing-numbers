import BookCrossing.K8.Data
import BookCrossing.K8.Short
import BookCrossing.Cyclic.WNear
/-! A type that is not optimal has positive slack with itself; the last three a-vertices are on the pages 0, 1, 2. -/
namespace BookCrossing.K8
open BookCrossing.Cyclic
set_option Elab.async false
theorem e012_00 : allI (Q8.diagT (reps.map Prod.fst)) 3 1215 = true := by decide +kernel
theorem e012_01 : allI (Q8.diagT (reps.map Prod.fst)) 3 1242 = true := by decide +kernel
theorem e012_02 : allI (Q8.diagT (reps.map Prod.fst)) 3 1269 = true := by decide +kernel
theorem e012_0 : allI (Q8.diagT (reps.map Prod.fst)) 4 1215 = true := allI_join e012_00 e012_01 e012_02
theorem e012_10 : allI (Q8.diagT (reps.map Prod.fst)) 3 1296 = true := by decide +kernel
theorem e012_11 : allI (Q8.diagT (reps.map Prod.fst)) 3 1323 = true := by decide +kernel
theorem e012_12 : allI (Q8.diagT (reps.map Prod.fst)) 3 1350 = true := by decide +kernel
theorem e012_1 : allI (Q8.diagT (reps.map Prod.fst)) 4 1296 = true := allI_join e012_10 e012_11 e012_12
theorem e012_20 : allI (Q8.diagT (reps.map Prod.fst)) 3 1377 = true := by decide +kernel
theorem e012_21 : allI (Q8.diagT (reps.map Prod.fst)) 3 1404 = true := by decide +kernel
theorem e012_22 : allI (Q8.diagT (reps.map Prod.fst)) 3 1431 = true := by decide +kernel
theorem e012_2 : allI (Q8.diagT (reps.map Prod.fst)) 4 1377 = true := allI_join e012_20 e012_21 e012_22
theorem diag_012 : allI (Q8.diagT (reps.map Prod.fst)) 5 1215 = true := allI_join e012_0 e012_1 e012_2
end BookCrossing.K8
