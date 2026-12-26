import BookCrossing.K8.Data
import BookCrossing.K8.Short
import BookCrossing.Cyclic.WNear
/-! A type that is not optimal has positive slack with itself; the last three a-vertices are on the pages 0, 0, 0. -/
namespace BookCrossing.K8
open BookCrossing.Cyclic
set_option Elab.async false
theorem e000_00 : allI (Q8.diagT (reps.map Prod.fst)) 3 0 = true := by decide +kernel
theorem e000_01 : allI (Q8.diagT (reps.map Prod.fst)) 3 27 = true := by decide +kernel
theorem e000_02 : allI (Q8.diagT (reps.map Prod.fst)) 3 54 = true := by decide +kernel
theorem e000_0 : allI (Q8.diagT (reps.map Prod.fst)) 4 0 = true := allI_join e000_00 e000_01 e000_02
theorem e000_10 : allI (Q8.diagT (reps.map Prod.fst)) 3 81 = true := by decide +kernel
theorem e000_11 : allI (Q8.diagT (reps.map Prod.fst)) 3 108 = true := by decide +kernel
theorem e000_12 : allI (Q8.diagT (reps.map Prod.fst)) 3 135 = true := by decide +kernel
theorem e000_1 : allI (Q8.diagT (reps.map Prod.fst)) 4 81 = true := allI_join e000_10 e000_11 e000_12
theorem e000_20 : allI (Q8.diagT (reps.map Prod.fst)) 3 162 = true := by decide +kernel
theorem e000_21 : allI (Q8.diagT (reps.map Prod.fst)) 3 189 = true := by decide +kernel
theorem e000_22 : allI (Q8.diagT (reps.map Prod.fst)) 3 216 = true := by decide +kernel
theorem e000_2 : allI (Q8.diagT (reps.map Prod.fst)) 4 162 = true := allI_join e000_20 e000_21 e000_22
theorem diag_000 : allI (Q8.diagT (reps.map Prod.fst)) 5 0 = true := allI_join e000_0 e000_1 e000_2
end BookCrossing.K8
