import BookCrossing.K9.Data
import BookCrossing.Cyclic.Parts
namespace BookCrossing.K9
-- one after the other, because every evaluation needs up to 2 GB of memory
set_option Elab.async false
theorem k_1_001_0 : C9.checkP 1 0 0 1 0 = true := by decide +kernel
theorem k_1_001_1 : C9.checkP 1 0 0 1 1 = true := by decide +kernel
theorem k_1_001_2 : C9.checkP 1 0 0 1 2 = true := by decide +kernel
theorem k_1_001 : C9.check 1 0 0 1 = true := C9.check_of (by decide) k_1_001_0 k_1_001_1 k_1_001_2
end BookCrossing.K9
