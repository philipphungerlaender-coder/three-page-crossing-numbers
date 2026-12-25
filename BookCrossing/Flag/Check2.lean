import BookCrossing.Flag.Word
import BookCrossing.Flag.Reduce
namespace BookCrossing.Flag
theorem check2 : okW (ent (wa 2)) (ent (wb 2)) = true := by decide +kernel
end BookCrossing.Flag
