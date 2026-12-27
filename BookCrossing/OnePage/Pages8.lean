import BookCrossing.OnePage.Main
import BookCrossing.OnePage.Data8
/-! The lower bounds for eight pages. The kernel checks the certificate for each of the ten cyclic orders. -/
set_option Elab.async false
namespace BookCrossing.OnePage
open BookCrossing
theorem c8_short : shortC C8 = true := by decide +kernel
theorem c8_small : (ten.all fun w => okB C8 w && okK C8 8 w) = true := by decide +kernel
theorem c8_0 : okW C8 0 = true := by decide +kernel
theorem c8_1 : okW C8 1 = true := by decide +kernel
theorem c8_2 : okW C8 2 = true := by decide +kernel
theorem c8_3 : okW C8 3 = true := by decide +kernel
theorem c8_4 : okW C8 4 = true := by decide +kernel
theorem c8_5 : okW C8 5 = true := by decide +kernel
theorem c8_6 : okW C8 6 = true := by decide +kernel
theorem c8_7 : okW C8 7 = true := by decide +kernel
theorem c8_8 : okW C8 8 = true := by decide +kernel
theorem c8_9 : okW C8 9 = true := by decide +kernel
theorem c8_ok : certOK C8 8 := certOK_of C8 8 c8_short (fun w hw => by have h := List.all_eq_true.1 c8_small w hw; rwa [Bool.and_eq_true] at h) c8_0 c8_1 c8_2 c8_3 c8_4 c8_5 c8_6 c8_7 c8_8 c8_9
/-- Every eight-page drawing of `K_{m,n}` has at least `(307 / 100000) m² n² - m n (m + n - 1) / 4` crossings. -/
theorem eight_pages {m n : Nat} (D : BookDrawing m n 8) : 1228 * (m * m * (n * n)) + 100000 * (m * n) ≤ 100000 * (4 * crossings D + m * n * (m + n)) :=
  lower_bound_const C8 c8_ok 307 100000 (by decide) (by decide) D
/-- For `m, n ≥ 200` every eight-page drawing of `K_{m,n}` has at least `(307 / 100000) m² n² - m n (m + n - 8) / 32` crossings. -/
theorem eight_pages_large {m n : Nat} (hm : 200 ≤ m) (hn : 200 ≤ n) (D : BookDrawing m n 8) :
    4 * 8 * 307 * (m * m * (n * n)) + 8 * 100000 * (m * n) ≤ 100000 * (4 * 8 * crossings D + m * n * (m + n)) :=
  lower_bound_large_const C8 c8_ok 307 100000 200 (by decide) (by decide) (by decide) hm hn D
end BookCrossing.OnePage
