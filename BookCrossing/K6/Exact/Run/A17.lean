import BookCrossing.K6.Exact.Search
import BookCrossing.K6.Exact.LV
/-! Created by `certificates/k6_exact/generate.py`. -/
namespace BookCrossing.K6.Exact
set_option Elab.async false
theorem a54_0 : part1 LV 54 14 0 134 = true := by decide +kernel
theorem a54_134 : part1 LV 54 14 134 620 = true := by decide +kernel
end BookCrossing.K6.Exact
