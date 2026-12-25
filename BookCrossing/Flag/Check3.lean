import BookCrossing.Flag.Word
import BookCrossing.Flag.Reduce
namespace BookCrossing.Flag
theorem check3 : okW (ent (wa 3)) (ent (wb 3)) = true := by decide +kernel
end BookCrossing.Flag
