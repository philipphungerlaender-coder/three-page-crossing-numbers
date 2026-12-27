import BookCrossing.K8.Cert
namespace BookCrossing.K8
set_option Elab.async false
theorem cr_3_0 : ((opt.drop 0).take 6).all (fun e => C8.rowO 3 e.c) = true := by decide +kernel
theorem cr_3_1 : ((opt.drop 6).take 6).all (fun e => C8.rowO 3 e.c) = true := by decide +kernel
theorem cr_3_2 : ((opt.drop 12).take 6).all (fun e => C8.rowO 3 e.c) = true := by decide +kernel
theorem cr_3_3 : ((opt.drop 18).take 6).all (fun e => C8.rowO 3 e.c) = true := by decide +kernel
theorem cr_3_4 : ((opt.drop 24).take 6).all (fun e => C8.rowO 3 e.c) = true := by decide +kernel
theorem cr_3_5 : ((opt.drop 30).take 6).all (fun e => C8.rowO 3 e.c) = true := by decide +kernel
theorem cr_3_6 : ((opt.drop 36).take 6).all (fun e => C8.rowO 3 e.c) = true := by decide +kernel
theorem cr_3_7 : ((opt.drop 42).take 6).all (fun e => C8.rowO 3 e.c) = true := by decide +kernel
theorem cr_3_8 : ((opt.drop 48).take 6).all (fun e => C8.rowO 3 e.c) = true := by decide +kernel
theorem cr_3_9 : ((opt.drop 54).take 6).all (fun e => C8.rowO 3 e.c) = true := by decide +kernel
theorem cr_3_10 : ((opt.drop 60).take 6).all (fun e => C8.rowO 3 e.c) = true := by decide +kernel
theorem cr_3_11 : ((opt.drop 66).take 6).all (fun e => C8.rowO 3 e.c) = true := by decide +kernel
end BookCrossing.K8
