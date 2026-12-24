import BookCrossing.Check.Periodic
/-! Drawings of `K_{7,n}` on three pages with about `1581 n² / 1964` crossings. -/
namespace BookCrossing.K7
open BookCrossing BookCrossing.Check

/-- 982 vertices in six classes: `(class, size)` -/
def sizes : List (Nat × Nat) := [(0, 267), (1, 82), (2, 85), (3, 263), (4, 274), (5, 11)]
/-- gaps and page functions of the classes: 2|2001112, 2|2001122, 3|0011222, 3|0011220, 6|1120021, 6|0120021 -/
def plan : Plan 7 where
  c := 6
  gap x := [2, 2, 3, 3, 6, 6].getD x 6
  pg x i := ([[2, 0, 0, 1, 1, 1, 2], [2, 0, 0, 1, 1, 2, 2], [0, 0, 1, 1, 2, 2, 2], [0, 0, 1, 1, 2, 2, 0], [1, 1, 2, 0, 0, 2, 1], [0, 1, 2, 0, 0, 2, 1]].getD x []).getD i 0
  W := spread sizes

theorem plan_length : plan.W.length = 982 := by decide +kernel
theorem plan_ok : plan.Ok where
  pos := by rw [plan_length]; decide
  lt := by decide +kernel
  mono := by decide +kernel
theorem plan_value : dsum plan.Co plan.W = 1552542 := by
  show dsum plan.Co (spread sizes) = 1552542
  rw [dsum_spread]; decide +kernel

/-- Upper bound: `1964` times the number of crossings of the drawing is at most `1581 (n + 981)²`. -/
theorem upper_bound (n : Nat) : 1964 * crossings (plan.drawing n) ≤ 1581 * ((n + 981) * (n + 981)) := by
  have h := Plan.crossings_le (P := plan) (by decide) plan_ok n ((n + 981) / 982) (by rw [plan_length]; omega)
  rw [plan_value] at h
  have h1 : 982 * ((n + 981) / 982) ≤ n + 981 := by omega
  generalize (n + 981) / 982 = Q at *
  have h2 := Nat.mul_le_mul h1 h1
  have h3 : 2 * crossings (plan.drawing n) ≤ Q * Q * 1552542 := by
    have e : ((Q * Q : Nat) : Int) = (Q : Int) * Q := Int.natCast_mul Q Q
    omega
  have h4 : 982 * Q * (982 * Q) = 964324 * (Q * Q) := by grind
  rw [h4] at h2
  generalize Q * Q = q at *
  omega
end BookCrossing.K7
