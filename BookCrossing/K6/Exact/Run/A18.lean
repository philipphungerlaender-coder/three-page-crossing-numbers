import BookCrossing.K6.Exact.Search
import BookCrossing.K6.Exact.LV
/-! Created by `certificates/k6_exact/generate.py`. -/
namespace BookCrossing.K6.Exact
set_option Elab.async false
theorem a54_620 : part1 LV 54 14 620 2266 = true := by decide +kernel
theorem a54_2266 : part1 LV 54 14 2266 4374 = true := by decide +kernel
theorem a55_0 : part1 LV 55 12 0 4374 = true := by decide +kernel
end BookCrossing.K6.Exact
