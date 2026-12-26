import BookCrossing.K9.Exact.Forms2
import BookCrossing.K9.Data
/-! Small facts about the shorter list for `L2`. -/
namespace BookCrossing.K9.Exact
open BookCrossing.Finite
theorem par2 : Par A2 w2 O2 H2 M2 E2 := par_of (by decide +kernel)
theorem good2 : good A2 X2 Y2 Z2 = true := by decide +kernel
theorem cov2a : covers A2.N X2 Q2a = true := by decide +kernel
theorem cov2b : covers A2.N Y2 Q2b = true := by decide +kernel
theorem cov2c : covers A2.N Z2 Q2c = true := by decide +kernel
theorem q2a : Q2a.check A2 = true := by decide +kernel
theorem q2b : Q2b.check A2 = true := by decide +kernel
theorem q2c : Q2c.check A2 = true := by decide +kernel
theorem red2 : red A2 9 (L2.zip ix2) = true := by decide +kernel
end BookCrossing.K9.Exact
