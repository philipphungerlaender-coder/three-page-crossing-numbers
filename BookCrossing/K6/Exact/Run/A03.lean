import BookCrossing.K6.Exact.Search
import BookCrossing.K6.Exact.LV
/-! Created by `certificates/k6_exact/generate.py`. -/
namespace BookCrossing.K6.Exact
set_option Elab.async false
theorem a31_0 : part1 LV 31 43 0 2859 = true := by decide +kernel
theorem a31_2859 : part1 LV 31 43 2859 4374 = true := by decide +kernel
theorem a32_0 : part1 LV 32 44 0 1773 = true := by decide +kernel
end BookCrossing.K6.Exact
