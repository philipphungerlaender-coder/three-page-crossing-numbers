import BookCrossing.K8.Small1.Sep.Cert
namespace BookCrossing.K8.Small1.Sep
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem t0 : allL (fun r => FC.sepT E S dm (E.comp dm) r) [0, 1] = true := by decide +kernel
theorem t1 : allL (fun r => FC.sepT E S dm (E.comp dm) r) [3, 4] = true := by decide +kernel
theorem t2 : allL (fun r => FC.sepT E S dm (E.comp dm) r) [5, 9] = true := by decide +kernel
theorem t3 : allL (fun r => FC.sepT E S dm (E.comp dm) r) [10, 11] = true := by decide +kernel
theorem t4 : allL (fun r => FC.sepT E S dm (E.comp dm) r) [12, 13] = true := by decide +kernel
theorem t5 : allL (fun r => FC.sepT E S dm (E.comp dm) r) [14, 15] = true := by decide +kernel
theorem t6 : allL (fun r => FC.sepT E S dm (E.comp dm) r) [16, 17] = true := by decide +kernel
theorem t7 : allL (fun r => FC.sepT E S dm (E.comp dm) r) [27, 28] = true := by decide +kernel
theorem t8 : allL (fun r => FC.sepT E S dm (E.comp dm) r) [29, 30] = true := by decide +kernel
theorem t9 : allL (fun r => FC.sepT E S dm (E.comp dm) r) [31, 32] = true := by decide +kernel
theorem t10 : allL (fun r => FC.sepT E S dm (E.comp dm) r) [33, 34] = true := by decide +kernel
theorem t11 : allL (fun r => FC.sepT E S dm (E.comp dm) r) [35, 36] = true := by decide +kernel
theorem t12 : allL (fun r => FC.sepT E S dm (E.comp dm) r) [37, 38] = true := by decide +kernel
theorem t13 : allL (fun r => FC.sepT E S dm (E.comp dm) r) [39, 40] = true := by decide +kernel
theorem t14 : allL (fun r => FC.sepT E S dm (E.comp dm) r) [41, 42] = true := by decide +kernel
theorem t15 : allL (fun r => FC.sepT E S dm (E.comp dm) r) [43, 44] = true := by decide +kernel
theorem t16 : allL (fun r => FC.sepT E S dm (E.comp dm) r) [45, 46] = true := by decide +kernel
theorem t17 : allL (fun r => FC.sepT E S dm (E.comp dm) r) [47, 48] = true := by decide +kernel
end BookCrossing.K8.Small1.Sep
