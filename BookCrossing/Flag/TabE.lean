import BookCrossing.Flag.Lit
import BookCrossing.Flag.Data
/-! Products of the rows of the table for the roots `a b b` on two pages, both directions together. The gaps are divided into parts to save memory. -/
namespace BookCrossing.Flag
set_option Elab.async false
literal gsB_0_0 := tabR (symB dd_1) [0, 5] [0, 5, 1, 4] by valB dd_1 0 [0, 5, 1, 4]
literal gsB_0_1 := tabR (symB dd_1) [0, 5] [2, 3, 6, 11] by valB dd_1 0 [2, 3, 6, 11]
literal gsB_0_2 := tabR (symB dd_1) [0, 5] [7, 10, 8, 9] by valB dd_1 0 [7, 10, 8, 9]
literal gsB_1_0 := tabR (symB dd_1) [1, 4] [0, 5, 1, 4] by valB dd_1 1 [0, 5, 1, 4]
literal gsB_1_1 := tabR (symB dd_1) [1, 4] [2, 3, 6, 11] by valB dd_1 1 [2, 3, 6, 11]
literal gsB_1_2 := tabR (symB dd_1) [1, 4] [7, 10, 8, 9] by valB dd_1 1 [7, 10, 8, 9]
literal gsB_2_0 := tabR (symB dd_1) [2, 3] [0, 5, 1, 4] by valB dd_1 2 [0, 5, 1, 4]
literal gsB_2_1 := tabR (symB dd_1) [2, 3] [2, 3, 6, 11] by valB dd_1 2 [2, 3, 6, 11]
literal gsB_2_2 := tabR (symB dd_1) [2, 3] [7, 10, 8, 9] by valB dd_1 2 [7, 10, 8, 9]
literal gsB_6_0 := tabR (symB dd_1) [6, 11] [0, 5, 1, 4] by valB dd_1 6 [0, 5, 1, 4]
literal gsB_6_1 := tabR (symB dd_1) [6, 11] [2, 3, 6, 11] by valB dd_1 6 [2, 3, 6, 11]
literal gsB_6_2 := tabR (symB dd_1) [6, 11] [7, 10, 8, 9] by valB dd_1 6 [7, 10, 8, 9]
literal gsB_7_0 := tabR (symB dd_1) [7, 10] [0, 5, 1, 4] by valB dd_1 7 [0, 5, 1, 4]
literal gsB_7_1 := tabR (symB dd_1) [7, 10] [2, 3, 6, 11] by valB dd_1 7 [2, 3, 6, 11]
literal gsB_7_2 := tabR (symB dd_1) [7, 10] [7, 10, 8, 9] by valB dd_1 7 [7, 10, 8, 9]
literal gsB_8_0 := tabR (symB dd_1) [8, 9] [0, 5, 1, 4] by valB dd_1 8 [0, 5, 1, 4]
literal gsB_8_1 := tabR (symB dd_1) [8, 9] [2, 3, 6, 11] by valB dd_1 8 [2, 3, 6, 11]
literal gsB_8_2 := tabR (symB dd_1) [8, 9] [7, 10, 8, 9] by valB dd_1 8 [7, 10, 8, 9]
end BookCrossing.Flag
