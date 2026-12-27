import BookCrossing.OnePage.Main
import BookCrossing.OnePage.Data7
/-! The lower bounds for seven pages. The kernel checks the certificate for each of the ten cyclic orders. -/
set_option Elab.async false
namespace BookCrossing.OnePage
open BookCrossing
theorem c7_short : shortC C7 = true := by decide +kernel
theorem c7_small : (ten.all fun w => okB C7 w && okK C7 7 w) = true := by decide +kernel
theorem c7_0 : okW C7 0 = true := by decide +kernel
theorem c7_1 : okW C7 1 = true := by decide +kernel
theorem c7_2 : okW C7 2 = true := by decide +kernel
theorem c7_3 : okW C7 3 = true := by decide +kernel
theorem c7_4 : okW C7 4 = true := by decide +kernel
theorem c7_5 : okW C7 5 = true := by decide +kernel
theorem c7_6 : okW C7 6 = true := by decide +kernel
theorem c7_7 : okW C7 7 = true := by decide +kernel
theorem c7_8 : okW C7 8 = true := by decide +kernel
theorem c7_9 : okW C7 9 = true := by decide +kernel
theorem c7_ok : certOK C7 7 := certOK_of C7 7 c7_short (fun w hw => by have h := List.all_eq_true.1 c7_small w hw; rwa [Bool.and_eq_true] at h) c7_0 c7_1 c7_2 c7_3 c7_4 c7_5 c7_6 c7_7 c7_8 c7_9
/-- Every seven-page drawing of `K_{m,n}` has at least `(211 / 50000) m² n² - m n (m + n - 1) / 4` crossings. -/
theorem seven_pages {m n : Nat} (D : BookDrawing m n 7) : 844 * (m * m * (n * n)) + 50000 * (m * n) ≤ 50000 * (4 * crossings D + m * n * (m + n)) :=
  lower_bound_const C7 c7_ok 211 50000 (by decide) (by decide) D
/-- For `m, n ≥ 200` every seven-page drawing of `K_{m,n}` has at least `(211 / 50000) m² n² - m n (m + n - 7) / 28` crossings. -/
theorem seven_pages_large {m n : Nat} (hm : 200 ≤ m) (hn : 200 ≤ n) (D : BookDrawing m n 7) :
    4 * 7 * 211 * (m * m * (n * n)) + 7 * 50000 * (m * n) ≤ 50000 * (4 * 7 * crossings D + m * n * (m + n)) :=
  lower_bound_large_const C7 c7_ok 211 50000 200 (by decide) (by decide) (by decide) hm hn D
end BookCrossing.OnePage
