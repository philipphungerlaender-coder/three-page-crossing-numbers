import BookCrossing.K9.Data
/-! The certificate for the list `L2`. -/
namespace BookCrossing.K9
open BookCrossing.Cyclic
theorem ok2 : L2.Ok 9 3 9 := Loc.fast_sound (o := 1000) (by decide +kernel)
end BookCrossing.K9
