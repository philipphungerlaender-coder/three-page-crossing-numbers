import BookCrossing.K9.Diag
/-! The two inequalities for the diagonal, for the page functions with the pages 0, 0, 0 at the last three a-vertices. -/
namespace BookCrossing.K9
set_option Elab.async false
theorem p0_000 : dP0 0 0 0 = true := by decide +kernel
theorem p1_000 : dP1 0 0 0 = true := by decide +kernel
theorem p2_000 : dP2 0 0 0 = true := by decide +kernel
theorem d_000 : C9.dCheck2 mu nu opt opt2 al1 al2 D1 D2 qf 0 0 0 = true := dCheck_of 0 0 0 p0_000 p1_000 p2_000
end BookCrossing.K9
