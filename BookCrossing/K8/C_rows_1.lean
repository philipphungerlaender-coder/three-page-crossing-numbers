import BookCrossing.K8.Cert
namespace BookCrossing.K8
set_option Elab.async false
theorem cr_1_0 : ((opt.drop 0).take 6).all (fun e => C8.rowO 1 e.c) = true := by decide +kernel
theorem cr_1_1 : ((opt.drop 6).take 6).all (fun e => C8.rowO 1 e.c) = true := by decide +kernel
theorem cr_1_2 : ((opt.drop 12).take 6).all (fun e => C8.rowO 1 e.c) = true := by decide +kernel
theorem cr_1_3 : ((opt.drop 18).take 6).all (fun e => C8.rowO 1 e.c) = true := by decide +kernel
theorem cr_1_4 : ((opt.drop 24).take 6).all (fun e => C8.rowO 1 e.c) = true := by decide +kernel
theorem cr_1_5 : ((opt.drop 30).take 6).all (fun e => C8.rowO 1 e.c) = true := by decide +kernel
theorem cr_1_6 : ((opt.drop 36).take 6).all (fun e => C8.rowO 1 e.c) = true := by decide +kernel
theorem cr_1_7 : ((opt.drop 42).take 6).all (fun e => C8.rowO 1 e.c) = true := by decide +kernel
theorem cr_1_8 : ((opt.drop 48).take 6).all (fun e => C8.rowO 1 e.c) = true := by decide +kernel
theorem cr_1_9 : ((opt.drop 54).take 6).all (fun e => C8.rowO 1 e.c) = true := by decide +kernel
theorem cr_1_10 : ((opt.drop 60).take 6).all (fun e => C8.rowO 1 e.c) = true := by decide +kernel
theorem cr_1_11 : ((opt.drop 66).take 6).all (fun e => C8.rowO 1 e.c) = true := by decide +kernel
end BookCrossing.K8
