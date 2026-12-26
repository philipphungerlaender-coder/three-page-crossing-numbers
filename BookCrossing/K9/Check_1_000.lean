import BookCrossing.K9.Data
import BookCrossing.Cyclic.Parts
namespace BookCrossing.K9
-- one after the other, because every evaluation needs up to 2 GB of memory
set_option Elab.async false
theorem k_1_000_0 : C9.checkP 1 0 0 0 0 = true := by decide +kernel
theorem k_1_000_1 : C9.checkP 1 0 0 0 1 = true := by decide +kernel
theorem k_1_000_2 : C9.checkP 1 0 0 0 2 = true := by decide +kernel
theorem k_1_000 : C9.check 1 0 0 0 = true := C9.check_of (by decide) k_1_000_0 k_1_000_1 k_1_000_2
end BookCrossing.K9
