import BookCrossing.OnePage.Main
import BookCrossing.OnePage.Data4
/-! The lower bounds for four pages. The kernel checks the certificate for each of the ten cyclic orders. -/
set_option Elab.async false
namespace BookCrossing.OnePage
open BookCrossing
theorem c4_short : shortC C4 = true := by decide +kernel
theorem c4_small : (ten.all fun w => okB C4 w && okK C4 4 w) = true := by decide +kernel
theorem c4_0 : okW C4 0 = true := by decide +kernel
theorem c4_1 : okW C4 1 = true := by decide +kernel
theorem c4_2 : okW C4 2 = true := by decide +kernel
theorem c4_3 : okW C4 3 = true := by decide +kernel
theorem c4_4 : okW C4 4 = true := by decide +kernel
theorem c4_5 : okW C4 5 = true := by decide +kernel
theorem c4_6 : okW C4 6 = true := by decide +kernel
theorem c4_7 : okW C4 7 = true := by decide +kernel
theorem c4_8 : okW C4 8 = true := by decide +kernel
theorem c4_9 : okW C4 9 = true := by decide +kernel
theorem c4_ok : certOK C4 4 := certOK_of C4 4 c4_short (fun w hw => by have h := List.all_eq_true.1 c4_small w hw; rwa [Bool.and_eq_true] at h) c4_0 c4_1 c4_2 c4_3 c4_4 c4_5 c4_6 c4_7 c4_8 c4_9
/-- Every four-page drawing of `K_{m,n}` has at least `(153 / 10000) m² n² - m n (m + n - 1) / 4` crossings. -/
theorem four_pages {m n : Nat} (D : BookDrawing m n 4) : 612 * (m * m * (n * n)) + 10000 * (m * n) ≤ 10000 * (4 * crossings D + m * n * (m + n)) :=
  lower_bound_const C4 c4_ok 153 10000 (by decide) (by decide) D
/-- For `m, n ≥ 200` every four-page drawing of `K_{m,n}` has at least `(153 / 10000) m² n² - m n (m + n - 4) / 16` crossings. -/
theorem four_pages_large {m n : Nat} (hm : 200 ≤ m) (hn : 200 ≤ n) (D : BookDrawing m n 4) :
    4 * 4 * 153 * (m * m * (n * n)) + 4 * 10000 * (m * n) ≤ 10000 * (4 * 4 * crossings D + m * n * (m + n)) :=
  lower_bound_large_const C4 c4_ok 153 10000 200 (by decide) (by decide) (by decide) hm hn D
end BookCrossing.OnePage
