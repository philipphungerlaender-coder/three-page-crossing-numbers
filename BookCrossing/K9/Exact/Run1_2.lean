import BookCrossing.K9.Exact.Data1
/-! Created by `certificates/m9/kurz/kurz.py`. -/
namespace BookCrossing.K9.Exact
open BookCrossing.Finite
set_option Elab.async false
theorem r1_12 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(27, 0, 65)] = true := by decide +kernel
theorem r1_13 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(28, 0, 65), (29, 0, 65)] = true := by decide +kernel
theorem r1_14 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(30, 0, 65)] = true := by decide +kernel
theorem r1_15 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(31, 0, 65), (32, 0, 65)] = true := by decide +kernel
theorem r1_16 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(33, 0, 65), (34, 0, 65)] = true := by decide +kernel
theorem r1_17 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(35, 0, 65)] = true := by decide +kernel
end BookCrossing.K9.Exact
