import BookCrossing.OnePage.Main
import BookCrossing.OnePage.Data6
/-! The lower bounds for six pages. The kernel checks the certificate for each of the ten cyclic orders. -/
set_option Elab.async false
namespace BookCrossing.OnePage
open BookCrossing
theorem c6_short : shortC C6 = true := by decide +kernel
theorem c6_small : (ten.all fun w => okB C6 w && okK C6 6 w) = true := by decide +kernel
theorem c6_0 : okW C6 0 = true := by decide +kernel
theorem c6_1 : okW C6 1 = true := by decide +kernel
theorem c6_2 : okW C6 2 = true := by decide +kernel
theorem c6_3 : okW C6 3 = true := by decide +kernel
theorem c6_4 : okW C6 4 = true := by decide +kernel
theorem c6_5 : okW C6 5 = true := by decide +kernel
theorem c6_6 : okW C6 6 = true := by decide +kernel
theorem c6_7 : okW C6 7 = true := by decide +kernel
theorem c6_8 : okW C6 8 = true := by decide +kernel
theorem c6_9 : okW C6 9 = true := by decide +kernel
theorem c6_ok : certOK C6 6 := certOK_of C6 6 c6_short (fun w hw => by have h := List.all_eq_true.1 c6_small w hw; rwa [Bool.and_eq_true] at h) c6_0 c6_1 c6_2 c6_3 c6_4 c6_5 c6_6 c6_7 c6_8 c6_9
/-- Every six-page drawing of `K_{m,n}` has at least `(61 / 10000) m² n² - m n (m + n - 1) / 4` crossings. -/
theorem six_pages {m n : Nat} (D : BookDrawing m n 6) : 244 * (m * m * (n * n)) + 10000 * (m * n) ≤ 10000 * (4 * crossings D + m * n * (m + n)) :=
  lower_bound_const C6 c6_ok 61 10000 (by decide) (by decide) D
/-- For `m, n ≥ 200` every six-page drawing of `K_{m,n}` has at least `(61 / 10000) m² n² - m n (m + n - 6) / 24` crossings. -/
theorem six_pages_large {m n : Nat} (hm : 200 ≤ m) (hn : 200 ≤ n) (D : BookDrawing m n 6) :
    4 * 6 * 61 * (m * m * (n * n)) + 6 * 10000 * (m * n) ≤ 10000 * (4 * 6 * crossings D + m * n * (m + n)) :=
  lower_bound_large_const C6 c6_ok 61 10000 200 (by decide) (by decide) (by decide) hm hn D
end BookCrossing.OnePage
