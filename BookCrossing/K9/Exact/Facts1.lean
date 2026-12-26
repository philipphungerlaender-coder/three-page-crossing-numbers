import BookCrossing.K9.Exact.Forms1
import BookCrossing.K9.Data
/-! Small facts about the shorter list for `L1`. -/
namespace BookCrossing.K9.Exact
open BookCrossing.Finite
theorem par1 : Par A1 w1 O1 H1 M1 E1 := par_of (by decide +kernel)
theorem good1 : good A1 X1 Y1 Z1 = true := by decide +kernel
theorem cov1a : covers A1.N X1 Q1a = true := by decide +kernel
theorem cov1b : covers A1.N Y1 Q1b = true := by decide +kernel
theorem cov1c : covers A1.N Z1 Q1c = true := by decide +kernel
theorem q1a : Q1a.check A1 = true := by decide +kernel
theorem q1b : Q1b.check A1 = true := by decide +kernel
theorem q1c : Q1c.check A1 = true := by decide +kernel
theorem red1 : red A1 9 (L1.zip ix1) = true := by decide +kernel
end BookCrossing.K9.Exact
