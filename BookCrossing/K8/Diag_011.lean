import BookCrossing.K8.Data
import BookCrossing.K8.Short
import BookCrossing.Cyclic.WNear
/-! A type that is not optimal has positive slack with itself; the last three a-vertices are on the pages 0, 1, 1. -/
namespace BookCrossing.K8
open BookCrossing.Cyclic
set_option Elab.async false
theorem e011_00 : allI (Q8.diagT (reps.map Prod.fst)) 3 972 = true := by decide +kernel
theorem e011_01 : allI (Q8.diagT (reps.map Prod.fst)) 3 999 = true := by decide +kernel
theorem e011_02 : allI (Q8.diagT (reps.map Prod.fst)) 3 1026 = true := by decide +kernel
theorem e011_0 : allI (Q8.diagT (reps.map Prod.fst)) 4 972 = true := allI_join e011_00 e011_01 e011_02
theorem e011_10 : allI (Q8.diagT (reps.map Prod.fst)) 3 1053 = true := by decide +kernel
theorem e011_11 : allI (Q8.diagT (reps.map Prod.fst)) 3 1080 = true := by decide +kernel
theorem e011_12 : allI (Q8.diagT (reps.map Prod.fst)) 3 1107 = true := by decide +kernel
theorem e011_1 : allI (Q8.diagT (reps.map Prod.fst)) 4 1053 = true := allI_join e011_10 e011_11 e011_12
theorem e011_20 : allI (Q8.diagT (reps.map Prod.fst)) 3 1134 = true := by decide +kernel
theorem e011_21 : allI (Q8.diagT (reps.map Prod.fst)) 3 1161 = true := by decide +kernel
theorem e011_22 : allI (Q8.diagT (reps.map Prod.fst)) 3 1188 = true := by decide +kernel
theorem e011_2 : allI (Q8.diagT (reps.map Prod.fst)) 4 1134 = true := allI_join e011_20 e011_21 e011_22
theorem diag_011 : allI (Q8.diagT (reps.map Prod.fst)) 5 972 = true := allI_join e011_0 e011_1 e011_2
end BookCrossing.K8
