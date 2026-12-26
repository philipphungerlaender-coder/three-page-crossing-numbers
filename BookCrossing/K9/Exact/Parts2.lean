import BookCrossing.Finite.Sets
import BookCrossing.K9.Exact.Run2_0
/-! Created by `certificates/m9/kurz/kurz.py`. -/
namespace BookCrossing.K9.Exact
open BookCrossing.Finite
attribute [local irreducible] parts
/-- pairs of a first element and a range for the second element -/
def list2 : List (Nat × Nat × Nat) :=
  [(0, 0, 49), (1, 0, 49), (2, 0, 49), (3, 0, 49), (4, 0, 49), (5, 0, 49), (6, 0, 49), (7, 0, 49), (8, 0, 49), (9, 0, 49), (10, 0, 49), (11, 0, 49), (12, 0, 49), (13, 0, 49), (14, 0, 49), (15, 0, 49), (16, 0, 49), (17, 0, 49), (18, 0, 49), (19, 0, 49), (20, 0, 49), (21, 0, 49), (22, 0, 49), (23, 0, 49)] ++ ([(24, 0, 49), (25, 0, 49), (26, 0, 49), (27, 0, 49), (28, 0, 49), (29, 0, 49), (30, 0, 49), (31, 0, 49), (32, 0, 49), (33, 0, 49), (34, 0, 49), (35, 0, 49), (36, 0, 49), (37, 0, 49), (38, 0, 49), (39, 0, 49)] ++ ([(40, 0, 49), (41, 0, 49), (42, 0, 49), (43, 0, 49), (44, 0, 49), (45, 0, 49), (46, 0, 49), (47, 0, 49), (48, 0, 49)]))
theorem all2 : parts w2 p2 TB2 O2 H2 M2 R2 E2 45 63 46 2 [6, 12, 21, 32] list2 = true := by
  unfold list2
  exact parts_app r2_0 (parts_app r2_1 (r2_2))
end BookCrossing.K9.Exact
