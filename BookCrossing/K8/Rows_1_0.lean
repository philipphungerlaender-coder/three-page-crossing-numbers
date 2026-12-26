import BookCrossing.K8.Data
import BookCrossing.K8.Opt
/-! The rows of the optimal page functions for the distance 1, part 1: the slack is at least `mu` times the cluster term. -/
namespace BookCrossing.K8
set_option Elab.async false
theorem r_1_0 : ((opt.drop 0).take 18).all (fun e => C8.rowW mu opt 1 e.c) = true := by decide +kernel
theorem r_1_1 : ((opt.drop 18).take 18).all (fun e => C8.rowW mu opt 1 e.c) = true := by decide +kernel
end BookCrossing.K8
