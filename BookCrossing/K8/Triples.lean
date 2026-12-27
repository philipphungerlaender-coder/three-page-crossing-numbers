import BookCrossing.K8.Vectors
import BookCrossing.Cyclic.Values
/-! Every type has at least 7 crossings with the three types of a triple from the base cluster. The number of crossings plus the value in the list `near` is at least 9. -/
namespace BookCrossing.K8
open BookCrossing.Cyclic
set_option Elab.async false

/-- test for a type with the distance `d` from the first gap; `d0`, `d1`, `d2` are its distances from the gaps of the three types (0 or 8 for the same gap) -/
noncomputable def tri (d d0 d1 d2 : Nat) : Bool := tri3V 8 8 9 (near.getD d []) (base.getD 0 []) (base.getD 1 []) (base.getD 2 []) d0 d1 d2
theorem t0a : tri 0 0 5 2 = true := by decide +kernel
theorem t0b : tri 0 8 5 2 = true := by decide +kernel
theorem t1 : tri 1 1 6 3 = true := by decide +kernel
theorem t2 : tri 2 2 7 4 = true := by decide +kernel
theorem t3a : tri 3 3 0 5 = true := by decide +kernel
theorem t3b : tri 3 3 8 5 = true := by decide +kernel
theorem t4 : tri 4 4 1 6 = true := by decide +kernel
theorem t5 : tri 5 5 2 7 = true := by decide +kernel
theorem t6a : tri 6 6 3 0 = true := by decide +kernel
theorem t6b : tri 6 6 3 8 = true := by decide +kernel
theorem t7 : tri 7 7 4 1 = true := by decide +kernel
theorem tri_all (d : Nat) (hd : d < 8) (d0 : Nat) (h0 : d0 ≤ 8) (d1 : Nat) (h1 : d1 ≤ 8) (d2 : Nat) (h2 : d2 ≤ 8) (e0 : d0 % 8 = d) (e1 : d1 % 8 = (d + 5) % 8) (e2 : d2 % 8 = (d + 2) % 8) : tri d d0 d1 d2 = true := by
  match d, hd with
  | 0, _ =>
    obtain rfl : d1 = 5 := by omega
    obtain rfl : d2 = 2 := by omega
    rcases (by omega : d0 = 0 ∨ d0 = 8) with rfl | rfl
    · exact t0a
    · exact t0b
  | 1, _ =>
    obtain rfl : d0 = 1 := by omega
    obtain rfl : d1 = 6 := by omega
    obtain rfl : d2 = 3 := by omega
    exact t1
  | 2, _ =>
    obtain rfl : d0 = 2 := by omega
    obtain rfl : d1 = 7 := by omega
    obtain rfl : d2 = 4 := by omega
    exact t2
  | 3, _ =>
    obtain rfl : d0 = 3 := by omega
    obtain rfl : d2 = 5 := by omega
    rcases (by omega : d1 = 0 ∨ d1 = 8) with rfl | rfl
    · exact t3a
    · exact t3b
  | 4, _ =>
    obtain rfl : d0 = 4 := by omega
    obtain rfl : d1 = 1 := by omega
    obtain rfl : d2 = 6 := by omega
    exact t4
  | 5, _ =>
    obtain rfl : d0 = 5 := by omega
    obtain rfl : d1 = 2 := by omega
    obtain rfl : d2 = 7 := by omega
    exact t5
  | 6, _ =>
    obtain rfl : d0 = 6 := by omega
    obtain rfl : d1 = 3 := by omega
    rcases (by omega : d2 = 0 ∨ d2 = 8) with rfl | rfl
    · exact t6a
    · exact t6b
  | 7, _ =>
    obtain rfl : d0 = 7 := by omega
    obtain rfl : d1 = 4 := by omega
    obtain rfl : d2 = 1 := by omega
    exact t7
end BookCrossing.K8
