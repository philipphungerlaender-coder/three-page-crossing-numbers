import BookCrossing.K9.Data
/-! The certificate for the list `L1`. -/
namespace BookCrossing.K9
open BookCrossing.Cyclic
theorem ok1 : L1.Ok 9 3 9 := Loc.fast_sound (o := 1000) (by decide +kernel)
end BookCrossing.K9
