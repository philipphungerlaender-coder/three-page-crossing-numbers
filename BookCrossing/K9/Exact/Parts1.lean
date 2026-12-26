import BookCrossing.Finite.Sets
import BookCrossing.K9.Exact.Run1_0
import BookCrossing.K9.Exact.Run1_1
import BookCrossing.K9.Exact.Run1_2
import BookCrossing.K9.Exact.Run1_3
import BookCrossing.K9.Exact.Run1_4
import BookCrossing.K9.Exact.Run1_5
import BookCrossing.K9.Exact.Run1_6
/-! Created by `certificates/m9/kurz/kurz.py`. -/
namespace BookCrossing.K9.Exact
open BookCrossing.Finite
attribute [local irreducible] parts
/-- pairs of a first element and a range for the second element -/
def list1 : List (Nat × Nat × Nat) :=
  [(0, 0, 65), (1, 0, 65), (2, 0, 65)] ++ ([(3, 0, 65), (4, 0, 65), (5, 0, 65)] ++ ([(6, 0, 65), (7, 0, 65), (8, 0, 65), (9, 0, 65)] ++ ([(10, 0, 65), (11, 0, 65)] ++ ([(12, 0, 65), (13, 0, 65)] ++ ([(14, 0, 65)] ++ ([(15, 0, 65), (16, 0, 65), (17, 0, 65)] ++ ([(18, 0, 65), (19, 0, 65), (20, 0, 65), (21, 0, 65)] ++ ([(22, 0, 65), (23, 0, 65)] ++ ([(24, 0, 65)] ++ ([(25, 0, 65)] ++ ([(26, 0, 65)] ++ ([(27, 0, 65)] ++ ([(28, 0, 65), (29, 0, 65)] ++ ([(30, 0, 65)] ++ ([(31, 0, 65), (32, 0, 65)] ++ ([(33, 0, 65), (34, 0, 65)] ++ ([(35, 0, 65)] ++ ([(36, 0, 65)] ++ ([(37, 0, 65)] ++ ([(38, 0, 65)] ++ ([(39, 0, 65)] ++ ([(40, 0, 65)] ++ ([(41, 0, 65)] ++ ([(42, 0, 65)] ++ ([(43, 0, 65)] ++ ([(44, 0, 65)] ++ ([(45, 0, 65)] ++ ([(46, 0, 65)] ++ ([(47, 0, 65)] ++ ([(48, 0, 65)] ++ ([(49, 0, 65), (50, 0, 65), (51, 0, 65)] ++ ([(52, 0, 64)] ++ ([(52, 64, 65), (53, 0, 65)] ++ ([(54, 0, 65), (55, 0, 65)] ++ ([(56, 0, 61)] ++ ([(56, 61, 65)] ++ ([(57, 0, 65)] ++ ([(58, 0, 65)] ++ ([(59, 0, 65)] ++ ([(60, 0, 65), (61, 0, 65), (62, 0, 65), (63, 0, 65), (64, 0, 65)]))))))))))))))))))))))))))))))))))))))))
theorem all1 : parts w1 p1 TB1 O1 H1 M1 R1 E1 45 63 46 2 [6, 12, 21, 32] list1 = true := by
  unfold list1
  exact parts_app r1_0 (parts_app r1_1 (parts_app r1_2 (parts_app r1_3 (parts_app r1_4 (parts_app r1_5 (parts_app r1_6 (parts_app r1_7 (parts_app r1_8 (parts_app r1_9 (parts_app r1_10 (parts_app r1_11 (parts_app r1_12 (parts_app r1_13 (parts_app r1_14 (parts_app r1_15 (parts_app r1_16 (parts_app r1_17 (parts_app r1_18 (parts_app r1_19 (parts_app r1_20 (parts_app r1_21 (parts_app r1_22 (parts_app r1_23 (parts_app r1_24 (parts_app r1_25 (parts_app r1_26 (parts_app r1_27 (parts_app r1_28 (parts_app r1_29 (parts_app r1_30 (parts_app r1_31 (parts_app r1_32 (parts_app r1_33 (parts_app r1_34 (parts_app r1_35 (parts_app r1_36 (parts_app r1_37 (parts_app r1_38 (parts_app r1_39 (r1_40))))))))))))))))))))))))))))))))))))))))
end BookCrossing.K9.Exact
