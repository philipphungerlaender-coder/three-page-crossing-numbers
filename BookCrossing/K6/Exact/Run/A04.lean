import BookCrossing.K6.Exact.Search
import BookCrossing.K6.Exact.LV
/-! Created by `certificates/k6_exact/generate.py`. -/
namespace BookCrossing.K6.Exact
set_option Elab.async false
theorem a32_1773 : part1 LV 32 44 1773 1860 = true := by decide +kernel
theorem a32_1860 : part1 LV 32 44 1860 2105 = true := by decide +kernel
theorem a32_2105 : part1 LV 32 44 2105 2212 = true := by decide +kernel
end BookCrossing.K6.Exact
