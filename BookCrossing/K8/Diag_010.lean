import BookCrossing.K8.Data
import BookCrossing.K8.Short
import BookCrossing.Cyclic.WNear
/-! A type that is not optimal has positive slack with itself; the last three a-vertices are on the pages 0, 1, 0. -/
namespace BookCrossing.K8
open BookCrossing.Cyclic
set_option Elab.async false
theorem e010_00 : allI (Q8.diagT (reps.map Prod.fst)) 3 729 = true := by decide +kernel
theorem e010_01 : allI (Q8.diagT (reps.map Prod.fst)) 3 756 = true := by decide +kernel
theorem e010_02 : allI (Q8.diagT (reps.map Prod.fst)) 3 783 = true := by decide +kernel
theorem e010_0 : allI (Q8.diagT (reps.map Prod.fst)) 4 729 = true := allI_join e010_00 e010_01 e010_02
theorem e010_10 : allI (Q8.diagT (reps.map Prod.fst)) 3 810 = true := by decide +kernel
theorem e010_11 : allI (Q8.diagT (reps.map Prod.fst)) 3 837 = true := by decide +kernel
theorem e010_12 : allI (Q8.diagT (reps.map Prod.fst)) 3 864 = true := by decide +kernel
theorem e010_1 : allI (Q8.diagT (reps.map Prod.fst)) 4 810 = true := allI_join e010_10 e010_11 e010_12
theorem e010_20 : allI (Q8.diagT (reps.map Prod.fst)) 3 891 = true := by decide +kernel
theorem e010_21 : allI (Q8.diagT (reps.map Prod.fst)) 3 918 = true := by decide +kernel
theorem e010_22 : allI (Q8.diagT (reps.map Prod.fst)) 3 945 = true := by decide +kernel
theorem e010_2 : allI (Q8.diagT (reps.map Prod.fst)) 4 891 = true := allI_join e010_20 e010_21 e010_22
theorem diag_010 : allI (Q8.diagT (reps.map Prod.fst)) 5 729 = true := allI_join e010_0 e010_1 e010_2
end BookCrossing.K8
