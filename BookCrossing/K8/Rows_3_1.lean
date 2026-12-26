import BookCrossing.K8.Data
import BookCrossing.K8.Opt
/-! The rows of the optimal page functions for the distance 3, part 2: the slack is at least `mu` times the cluster term. -/
namespace BookCrossing.K8
set_option Elab.async false
theorem r_3_2 : ((opt.drop 36).take 18).all (fun e => C8.rowW mu opt 3 e.c) = true := by decide +kernel
theorem r_3_3 : ((opt.drop 54).take 18).all (fun e => C8.rowW mu opt 3 e.c) = true := by decide +kernel
end BookCrossing.K8
