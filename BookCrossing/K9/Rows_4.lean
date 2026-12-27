import BookCrossing.K9.Data
import BookCrossing.K9.Opt
import BookCrossing.Cyclic.Two
/-! The rows of the page functions in the clusters for the distance 4: the slack is at least the sum of the two cluster terms. The list of the clusters is split into twelve parts, so that each check needs little memory. -/
namespace BookCrossing.K9
set_option Elab.async false
theorem r_4_0 : ((opt.drop 0).take 4).all (fun e => C9.rowW2 mu nu opt opt2 4 e.c) = true := by decide +kernel
theorem r_4_1 : ((opt.drop 4).take 4).all (fun e => C9.rowW2 mu nu opt opt2 4 e.c) = true := by decide +kernel
theorem r_4_2 : ((opt.drop 8).take 4).all (fun e => C9.rowW2 mu nu opt opt2 4 e.c) = true := by decide +kernel
theorem r_4_3 : ((opt.drop 12).take 4).all (fun e => C9.rowW2 mu nu opt opt2 4 e.c) = true := by decide +kernel
theorem r_4_4 : ((opt.drop 16).take 4).all (fun e => C9.rowW2 mu nu opt opt2 4 e.c) = true := by decide +kernel
theorem r_4_5 : ((opt.drop 20).take 4).all (fun e => C9.rowW2 mu nu opt opt2 4 e.c) = true := by decide +kernel
theorem r_4_6 : ((opt.drop 24).take 4).all (fun e => C9.rowW2 mu nu opt opt2 4 e.c) = true := by decide +kernel
theorem r_4_7 : ((opt.drop 28).take 4).all (fun e => C9.rowW2 mu nu opt opt2 4 e.c) = true := by decide +kernel
theorem r_4_8 : ((opt.drop 32).take 4).all (fun e => C9.rowW2 mu nu opt opt2 4 e.c) = true := by decide +kernel
theorem r_4_9 : ((opt.drop 36).take 4).all (fun e => C9.rowW2 mu nu opt opt2 4 e.c) = true := by decide +kernel
theorem r_4_10 : ((opt.drop 40).take 4).all (fun e => C9.rowW2 mu nu opt opt2 4 e.c) = true := by decide +kernel
theorem r_4_11 : ((opt.drop 44).take 4).all (fun e => C9.rowW2 mu nu opt opt2 4 e.c) = true := by decide +kernel
theorem r_4 : ∀ j, j < 12 → ((opt.drop (4 * j)).take 4).all (fun e => C9.rowW2 mu nu opt opt2 4 e.c) = true
  | 0, _ => r_4_0
  | 1, _ => r_4_1
  | 2, _ => r_4_2
  | 3, _ => r_4_3
  | 4, _ => r_4_4
  | 5, _ => r_4_5
  | 6, _ => r_4_6
  | 7, _ => r_4_7
  | 8, _ => r_4_8
  | 9, _ => r_4_9
  | 10, _ => r_4_10
  | 11, _ => r_4_11
  | n + 12, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 12 n))
end BookCrossing.K9
