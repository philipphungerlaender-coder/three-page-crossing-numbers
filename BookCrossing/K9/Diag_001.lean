import BookCrossing.K9.Diag
/-! The two inequalities for the diagonal, for the page functions with the pages 0, 0, 1 at the last three a-vertices. -/
namespace BookCrossing.K9
set_option Elab.async false
theorem p0_001 : dP0 0 0 1 = true := by decide +kernel
theorem p1_001 : dP1 0 0 1 = true := by decide +kernel
theorem p2_001 : dP2 0 0 1 = true := by decide +kernel
theorem d_001 : C9.dCheck2 mu nu opt opt2 al1 al2 D1 D2 qf 0 0 1 = true := dCheck_of 0 0 1 p0_001 p1_001 p2_001
end BookCrossing.K9
