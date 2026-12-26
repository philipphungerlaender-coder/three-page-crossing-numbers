import BookCrossing.K8.Facts
import BookCrossing.K8.Check_0_0000
import BookCrossing.K8.Check_0_0001
import BookCrossing.K8.Check_0_0010
import BookCrossing.K8.Check_0_0011
import BookCrossing.K8.Check_0_0012
import BookCrossing.K8.Check_0_0100
import BookCrossing.K8.Check_0_0101
import BookCrossing.K8.Check_0_0102
import BookCrossing.K8.Check_0_0110
import BookCrossing.K8.Check_0_0111
import BookCrossing.K8.Check_0_0112
import BookCrossing.K8.Check_0_0120
import BookCrossing.K8.Check_0_0121
import BookCrossing.K8.Check_0_0122
import BookCrossing.K8.Check_1_0000
import BookCrossing.K8.Check_1_0001
import BookCrossing.K8.Check_1_0010
import BookCrossing.K8.Check_1_0011
import BookCrossing.K8.Check_1_0012
import BookCrossing.K8.Check_1_0100
import BookCrossing.K8.Check_1_0101
import BookCrossing.K8.Check_1_0102
import BookCrossing.K8.Check_1_0110
import BookCrossing.K8.Check_1_0111
import BookCrossing.K8.Check_1_0112
import BookCrossing.K8.Check_1_0120
import BookCrossing.K8.Check_1_0121
import BookCrossing.K8.Check_1_0122
import BookCrossing.K8.Check_2_0000
import BookCrossing.K8.Check_2_0001
import BookCrossing.K8.Check_2_0010
import BookCrossing.K8.Check_2_0011
import BookCrossing.K8.Check_2_0012
import BookCrossing.K8.Check_2_0100
import BookCrossing.K8.Check_2_0101
import BookCrossing.K8.Check_2_0102
import BookCrossing.K8.Check_2_0110
import BookCrossing.K8.Check_2_0111
import BookCrossing.K8.Check_2_0112
import BookCrossing.K8.Check_2_0120
import BookCrossing.K8.Check_2_0121
import BookCrossing.K8.Check_2_0122
import BookCrossing.K8.Check_3_0000
import BookCrossing.K8.Check_3_0001
import BookCrossing.K8.Check_3_0010
import BookCrossing.K8.Check_3_0011
import BookCrossing.K8.Check_3_0012
import BookCrossing.K8.Check_3_0100
import BookCrossing.K8.Check_3_0101
import BookCrossing.K8.Check_3_0102
import BookCrossing.K8.Check_3_0110
import BookCrossing.K8.Check_3_0111
import BookCrossing.K8.Check_3_0112
import BookCrossing.K8.Check_3_0120
import BookCrossing.K8.Check_3_0121
import BookCrossing.K8.Check_3_0122
import BookCrossing.K8.Check_4_0000
import BookCrossing.K8.Check_4_0001
import BookCrossing.K8.Check_4_0010
import BookCrossing.K8.Check_4_0011
import BookCrossing.K8.Check_4_0012
import BookCrossing.K8.Check_4_0100
import BookCrossing.K8.Check_4_0101
import BookCrossing.K8.Check_4_0102
import BookCrossing.K8.Check_4_0110
import BookCrossing.K8.Check_4_0111
import BookCrossing.K8.Check_4_0112
import BookCrossing.K8.Check_4_0120
import BookCrossing.K8.Check_4_0121
import BookCrossing.K8.Check_4_0122
/-! # The lower bound for `K_{8,n}` -/
namespace BookCrossing.K8
open BookCrossing BookCrossing.Check BookCrossing.Cyclic BookCrossing.Weighted

theorem checks (d : Nat) (h : 2 * d ≤ 8) : Q8.Checks d := by
  match d, h with
  | 0, _ => exact ⟨k_0_0000, k_0_0001, k_0_0010, k_0_0011, k_0_0012, k_0_0100, k_0_0101, k_0_0102, k_0_0110, k_0_0111, k_0_0112, k_0_0120, k_0_0121, k_0_0122⟩
  | 1, _ => exact ⟨k_1_0000, k_1_0001, k_1_0010, k_1_0011, k_1_0012, k_1_0100, k_1_0101, k_1_0102, k_1_0110, k_1_0111, k_1_0112, k_1_0120, k_1_0121, k_1_0122⟩
  | 2, _ => exact ⟨k_2_0000, k_2_0001, k_2_0010, k_2_0011, k_2_0012, k_2_0100, k_2_0101, k_2_0102, k_2_0110, k_2_0111, k_2_0112, k_2_0120, k_2_0121, k_2_0122⟩
  | 3, _ => exact ⟨k_3_0000, k_3_0001, k_3_0010, k_3_0011, k_3_0012, k_3_0100, k_3_0101, k_3_0102, k_3_0110, k_3_0111, k_3_0112, k_3_0120, k_3_0121, k_3_0122⟩
  | 4, _ => exact ⟨k_4_0000, k_4_0001, k_4_0010, k_4_0011, k_4_0012, k_4_0100, k_4_0101, k_4_0102, k_4_0110, k_4_0111, k_4_0112, k_4_0120, k_4_0121, k_4_0122⟩

/-- Every 3-page drawing of `K_{8,n}` has at least `(7 n² - 84 n) / 6` crossings. -/
theorem lower_bound (n : Nat) (D : BookDrawing 8 n 3) : 7 * (n * n) ≤ 6 * crossings D + 84 * n := by
  have h : 7 * (n * n) ≤ 2 * 3 * crossings D + 3 * 28 * n :=
    WC.weighted_lower Q8 28 ok inv_A inv_B geo (by decide) (by decide) (fun d h => ⟨cap d h, checks d h⟩) self n D
  omega
end BookCrossing.K8
