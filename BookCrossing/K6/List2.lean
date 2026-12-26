import BookCrossing.K6.Data
/-! The certificate for the list `L2`. -/
namespace BookCrossing.K6
open BookCrossing.Cyclic
theorem ok2 : L2.Ok 6 1 3 := Loc.fast_sound (o := 1000) (by decide +kernel)
end BookCrossing.K6
