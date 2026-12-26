import BookCrossing.K9.Exact.Data1
/-! Created by `certificates/m9/kurz/kurz.py`. -/
namespace BookCrossing.K9.Exact
open BookCrossing.Finite
set_option Elab.async false
theorem r1_36 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(56, 61, 65)] = true := by decide +kernel
theorem r1_37 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(57, 0, 65)] = true := by decide +kernel
theorem r1_38 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(58, 0, 65)] = true := by decide +kernel
theorem r1_39 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(59, 0, 65)] = true := by decide +kernel
theorem r1_40 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] [(60, 0, 65), (61, 0, 65), (62, 0, 65), (63, 0, 65), (64, 0, 65)] = true := by decide +kernel
end BookCrossing.K9.Exact
