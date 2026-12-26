import BookCrossing.K9.Data
import BookCrossing.Cyclic.Parts
namespace BookCrossing.K9
-- one after the other, because every evaluation needs up to 2 GB of memory
set_option Elab.async false
theorem k_3_011_0 : C9.checkP 3 0 1 1 0 = true := by decide +kernel
theorem k_3_011_1 : C9.checkP 3 0 1 1 1 = true := by decide +kernel
theorem k_3_011_2 : C9.checkP 3 0 1 1 2 = true := by decide +kernel
theorem k_3_011 : C9.check 3 0 1 1 = true := C9.check_of (by decide) k_3_011_0 k_3_011_1 k_3_011_2
end BookCrossing.K9
