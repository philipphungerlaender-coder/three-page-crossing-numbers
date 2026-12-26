import BookCrossing.K9.Exact.Data1
/-! Created by `certificates/m9/kurz/kurz.py`. -/
namespace BookCrossing.K9.Exact
open BookCrossing.Finite
set_option Elab.async false
theorem r1_6 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(15, 0, 65), (16, 0, 65), (17, 0, 65)] = true := by decide +kernel
theorem r1_7 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(18, 0, 65), (19, 0, 65), (20, 0, 65), (21, 0, 65)] = true := by decide +kernel
theorem r1_8 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(22, 0, 65), (23, 0, 65)] = true := by decide +kernel
theorem r1_9 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(24, 0, 65)] = true := by decide +kernel
theorem r1_10 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(25, 0, 65)] = true := by decide +kernel
theorem r1_11 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(26, 0, 65)] = true := by decide +kernel
end BookCrossing.K9.Exact
