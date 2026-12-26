import BookCrossing.K6.Data
/-! The certificate for the list `L1`. -/
namespace BookCrossing.K6
open BookCrossing.Cyclic
theorem ok1 : L1.Ok 6 1 3 := Loc.fast_sound (o := 1000) (by decide +kernel)
end BookCrossing.K6
