import BookCrossing.K9.Diag
/-! The two inequalities for the diagonal, for the page functions with the pages 0, 1, 1 at the last three a-vertices. -/
namespace BookCrossing.K9
set_option Elab.async false
theorem p0_011 : dP0 0 1 1 = true := by decide +kernel
theorem p1_011 : dP1 0 1 1 = true := by decide +kernel
theorem p2_011 : dP2 0 1 1 = true := by decide +kernel
theorem d_011 : C9.dCheck2 mu nu opt opt2 al1 al2 D1 D2 qf 0 1 1 = true := dCheck_of 0 1 1 p0_011 p1_011 p2_011
end BookCrossing.K9
