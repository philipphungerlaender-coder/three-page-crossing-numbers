import BookCrossing.Flag.Lit
import BookCrossing.Flag.Data
/-! Products of the rows of the table for the roots `a b b` on one page, both directions and both choices of the names together. The gaps are divided into parts to save memory. -/
namespace BookCrossing.Flag
set_option Elab.async false
literal gsA_0_0 := tabR (symA dd_0) [0, 5] [0, 5, 1, 4] by valA dd_0 0 [0, 5, 1, 4]
literal gsA_0_1 := tabR (symA dd_0) [0, 5] [2, 3, 6, 11] by valA dd_0 0 [2, 3, 6, 11]
literal gsA_0_2 := tabR (symA dd_0) [0, 5] [7, 10, 8, 9] by valA dd_0 0 [7, 10, 8, 9]
literal gsA_1_0 := tabR (symA dd_0) [1, 4] [0, 5, 1, 4] by valA dd_0 1 [0, 5, 1, 4]
literal gsA_1_1 := tabR (symA dd_0) [1, 4] [2, 3, 6, 11] by valA dd_0 1 [2, 3, 6, 11]
literal gsA_1_2 := tabR (symA dd_0) [1, 4] [7, 10, 8, 9] by valA dd_0 1 [7, 10, 8, 9]
literal gsA_2_0 := tabR (symA dd_0) [2, 3] [0, 5, 1, 4] by valA dd_0 2 [0, 5, 1, 4]
literal gsA_2_1 := tabR (symA dd_0) [2, 3] [2, 3, 6, 11] by valA dd_0 2 [2, 3, 6, 11]
literal gsA_2_2 := tabR (symA dd_0) [2, 3] [7, 10, 8, 9] by valA dd_0 2 [7, 10, 8, 9]
literal gsA_6_0 := tabR (symA dd_0) [6, 11] [0, 5, 1, 4] by valA dd_0 6 [0, 5, 1, 4]
literal gsA_6_1 := tabR (symA dd_0) [6, 11] [2, 3, 6, 11] by valA dd_0 6 [2, 3, 6, 11]
literal gsA_6_2 := tabR (symA dd_0) [6, 11] [7, 10, 8, 9] by valA dd_0 6 [7, 10, 8, 9]
literal gsA_7_0 := tabR (symA dd_0) [7, 10] [0, 5, 1, 4] by valA dd_0 7 [0, 5, 1, 4]
literal gsA_7_1 := tabR (symA dd_0) [7, 10] [2, 3, 6, 11] by valA dd_0 7 [2, 3, 6, 11]
literal gsA_7_2 := tabR (symA dd_0) [7, 10] [7, 10, 8, 9] by valA dd_0 7 [7, 10, 8, 9]
literal gsA_8_0 := tabR (symA dd_0) [8, 9] [0, 5, 1, 4] by valA dd_0 8 [0, 5, 1, 4]
literal gsA_8_1 := tabR (symA dd_0) [8, 9] [2, 3, 6, 11] by valA dd_0 8 [2, 3, 6, 11]
literal gsA_8_2 := tabR (symA dd_0) [8, 9] [7, 10, 8, 9] by valA dd_0 8 [7, 10, 8, 9]
end BookCrossing.Flag
