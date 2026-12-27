import BookCrossing.OnePage.Main
import BookCrossing.OnePage.Data5
/-! The lower bounds for five pages. The kernel checks the certificate for each of the ten cyclic orders. -/
set_option Elab.async false
namespace BookCrossing.OnePage
open BookCrossing
theorem c5_short : shortC C5 = true := by decide +kernel
theorem c5_small : (ten.all fun w => okB C5 w && okK C5 5 w) = true := by decide +kernel
theorem c5_0 : okW C5 0 = true := by decide +kernel
theorem c5_1 : okW C5 1 = true := by decide +kernel
theorem c5_2 : okW C5 2 = true := by decide +kernel
theorem c5_3 : okW C5 3 = true := by decide +kernel
theorem c5_4 : okW C5 4 = true := by decide +kernel
theorem c5_5 : okW C5 5 = true := by decide +kernel
theorem c5_6 : okW C5 6 = true := by decide +kernel
theorem c5_7 : okW C5 7 = true := by decide +kernel
theorem c5_8 : okW C5 8 = true := by decide +kernel
theorem c5_9 : okW C5 9 = true := by decide +kernel
theorem c5_ok : certOK C5 5 := certOK_of C5 5 c5_short (fun w hw => by have h := List.all_eq_true.1 c5_small w hw; rwa [Bool.and_eq_true] at h) c5_0 c5_1 c5_2 c5_3 c5_4 c5_5 c5_6 c5_7 c5_8 c5_9
/-- Every five-page drawing of `K_{m,n}` has at least `(467 / 50000) m² n² - m n (m + n - 1) / 4` crossings. -/
theorem five_pages {m n : Nat} (D : BookDrawing m n 5) : 1868 * (m * m * (n * n)) + 50000 * (m * n) ≤ 50000 * (4 * crossings D + m * n * (m + n)) :=
  lower_bound_const C5 c5_ok 467 50000 (by decide) (by decide) D
/-- For `m, n ≥ 200` every five-page drawing of `K_{m,n}` has at least `(467 / 50000) m² n² - m n (m + n - 5) / 20` crossings. -/
theorem five_pages_large {m n : Nat} (hm : 200 ≤ m) (hn : 200 ≤ n) (D : BookDrawing m n 5) :
    4 * 5 * 467 * (m * m * (n * n)) + 5 * 50000 * (m * n) ≤ 50000 * (4 * 5 * crossings D + m * n * (m + n)) :=
  lower_bound_large_const C5 c5_ok 467 50000 200 (by decide) (by decide) (by decide) hm hn D
end BookCrossing.OnePage
