import BookCrossing.K6.Exact.Search
import BookCrossing.K6.Exact.LV
/-! Created by `certificates/k6_exact/generate.py`. -/
namespace BookCrossing.K6.Exact
set_option Elab.async false
theorem a32_2699 : part1 LV 32 44 2699 3406 = true := by decide +kernel
theorem a32_3406 : part1 LV 32 44 3406 3568 = true := by decide +kernel
theorem a32_3568 : part1 LV 32 44 3568 4374 = true := by decide +kernel
end BookCrossing.K6.Exact
