import BookCrossing.K6.Exact.Search
import BookCrossing.K6.Exact.LV
/-! Created by `certificates/k6_exact/generate.py`. -/
namespace BookCrossing.K6.Exact
set_option Elab.async false
theorem a30_0 : part1 LV 30 42 0 2098 = true := by decide +kernel
theorem a30_2098 : part1 LV 30 42 2098 4374 = true := by decide +kernel
end BookCrossing.K6.Exact
