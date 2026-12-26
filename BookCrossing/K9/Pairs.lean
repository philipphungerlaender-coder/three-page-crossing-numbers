import BookCrossing.K9.Check_0_000
import BookCrossing.K9.Check_0_001
import BookCrossing.K9.Check_0_010
import BookCrossing.K9.Check_0_011
import BookCrossing.K9.Check_0_012
import BookCrossing.K9.Check_1_000
import BookCrossing.K9.Check_1_001
import BookCrossing.K9.Check_1_010
import BookCrossing.K9.Check_1_011
import BookCrossing.K9.Check_1_012
import BookCrossing.K9.Check_2_000
import BookCrossing.K9.Check_2_001
import BookCrossing.K9.Check_2_010
import BookCrossing.K9.Check_2_011
import BookCrossing.K9.Check_2_012
import BookCrossing.K9.Check_3_000
import BookCrossing.K9.Check_3_001
import BookCrossing.K9.Check_3_010
import BookCrossing.K9.Check_3_011
import BookCrossing.K9.Check_3_012
import BookCrossing.K9.Check_4_000
import BookCrossing.K9.Check_4_001
import BookCrossing.K9.Check_4_010
import BookCrossing.K9.Check_4_011
import BookCrossing.K9.Check_4_012
/-! The inequality for all pairs of types. -/
namespace BookCrossing.K9
open BookCrossing.Cyclic
theorem pairs (d : Nat) (h : 2 * d ≤ 9) : C9.Checks d := by
  match d, h with
  | 0, _ => exact ⟨k_0_000, k_0_001, k_0_010, k_0_011, k_0_012⟩
  | 1, _ => exact ⟨k_1_000, k_1_001, k_1_010, k_1_011, k_1_012⟩
  | 2, _ => exact ⟨k_2_000, k_2_001, k_2_010, k_2_011, k_2_012⟩
  | 3, _ => exact ⟨k_3_000, k_3_001, k_3_010, k_3_011, k_3_012⟩
  | 4, _ => exact ⟨k_4_000, k_4_001, k_4_010, k_4_011, k_4_012⟩
/-- the inequality for the diagonal -/
theorem diag : C9.DCheck K al 9 := ⟨d_000, d_001, d_010, d_011, d_012⟩
end BookCrossing.K9
