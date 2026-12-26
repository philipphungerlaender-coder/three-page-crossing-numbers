import BookCrossing.K6.Exact.Search
import BookCrossing.K6.Exact.LV
/-! Created by `certificates/k6_exact/generate.py`. -/
namespace BookCrossing.K6.Exact
set_option Elab.async false
theorem a59_0 : part1 LV 59 119 0 4374 = true := by decide +kernel
theorem a60_0 : part1 LV 60 82 0 4374 = true := by decide +kernel
theorem a61_0 : part1 LV 61 41 0 3163 = true := by decide +kernel
theorem a61_3163 : part1 LV 61 41 3163 4374 = true := by decide +kernel
end BookCrossing.K6.Exact
