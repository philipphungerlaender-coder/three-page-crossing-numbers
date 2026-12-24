import BookCrossing.Check.Periodic
/-! Drawings of `K_{5,n}` on three pages with about `71 n² / 228` crossings. -/
namespace BookCrossing.K5
open BookCrossing BookCrossing.Check

/-- 114 vertices in six classes: `(class, size)` -/
def sizes : List (Nat × Nat) := [(0, 33), (1, 4), (2, 26), (3, 15), (4, 1), (5, 35)]
/-- gaps and page functions of the classes: 1|02211, 1|02111, 1|02110, 1|02100, 3|22012, 3|20012 -/
def plan : Plan 5 where
  c := 6
  gap x := [1, 1, 1, 1, 3, 3].getD x 3
  pg x i := ([[0, 2, 2, 1, 1], [0, 2, 1, 1, 1], [0, 2, 1, 1, 0], [0, 2, 1, 0, 0], [2, 2, 0, 1, 2], [2, 0, 0, 1, 2]].getD x []).getD i 0
  W := spread sizes

theorem plan_length : plan.W.length = 114 := by decide +kernel
theorem plan_ok : plan.Ok where
  pos := by rw [plan_length]; decide
  lt := by decide +kernel
  mono := by decide +kernel
theorem plan_value : dsum plan.Co plan.W = 8094 := by
  show dsum plan.Co (spread sizes) = 8094
  rw [dsum_spread]; decide +kernel

/-- Upper bound: `228` times the number of crossings of the drawing is at most `71 (n + 113)²`. -/
theorem upper_bound (n : Nat) : 228 * crossings (plan.drawing n) ≤ 71 * ((n + 113) * (n + 113)) := by
  have h := Plan.crossings_le (P := plan) (by decide) plan_ok n ((n + 113) / 114) (by rw [plan_length]; omega)
  rw [plan_value] at h
  have h1 : 114 * ((n + 113) / 114) ≤ n + 113 := by omega
  generalize (n + 113) / 114 = Q at *
  have h2 := Nat.mul_le_mul h1 h1
  have h3 : 2 * crossings (plan.drawing n) ≤ Q * Q * 8094 := by
    have e : ((Q * Q : Nat) : Int) = (Q : Int) * Q := Int.natCast_mul Q Q
    omega
  have h4 : 114 * Q * (114 * Q) = 12996 * (Q * Q) := by grind
  rw [h4] at h2
  generalize Q * Q = q at *
  omega
end BookCrossing.K5
