import BookCrossing.K9.Exact.Data1
/-! Created by `certificates/m9/kurz/kurz.py`. -/
namespace BookCrossing.K9.Exact
open BookCrossing.Finite
set_option Elab.async false
theorem r1_0 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(0, 0, 65), (1, 0, 65), (2, 0, 65)] = true := by decide +kernel
theorem r1_1 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(3, 0, 65), (4, 0, 65), (5, 0, 65)] = true := by decide +kernel
theorem r1_2 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(6, 0, 65), (7, 0, 65), (8, 0, 65), (9, 0, 65)] = true := by decide +kernel
theorem r1_3 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(10, 0, 65), (11, 0, 65)] = true := by decide +kernel
theorem r1_4 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(12, 0, 65), (13, 0, 65)] = true := by decide +kernel
theorem r1_5 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(14, 0, 65)] = true := by decide +kernel
end BookCrossing.K9.Exact
