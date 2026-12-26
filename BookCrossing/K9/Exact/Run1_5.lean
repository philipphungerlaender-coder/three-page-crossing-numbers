import BookCrossing.K9.Exact.Data1
/-! Created by `certificates/m9/kurz/kurz.py`. -/
namespace BookCrossing.K9.Exact
open BookCrossing.Finite
set_option Elab.async false
theorem r1_30 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(48, 0, 65)] = true := by decide +kernel
theorem r1_31 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(49, 0, 65), (50, 0, 65), (51, 0, 65)] = true := by decide +kernel
theorem r1_32 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(52, 0, 64)] = true := by decide +kernel
theorem r1_33 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(52, 64, 65), (53, 0, 65)] = true := by decide +kernel
theorem r1_34 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(54, 0, 65), (55, 0, 65)] = true := by decide +kernel
theorem r1_35 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(56, 0, 61)] = true := by decide +kernel
end BookCrossing.K9.Exact
