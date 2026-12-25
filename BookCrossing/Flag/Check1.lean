import BookCrossing.Flag.Word
import BookCrossing.Flag.Reduce
namespace BookCrossing.Flag
theorem check1 : okW (ent (wa 1)) (ent (wb 1)) = true := by decide +kernel
end BookCrossing.Flag
