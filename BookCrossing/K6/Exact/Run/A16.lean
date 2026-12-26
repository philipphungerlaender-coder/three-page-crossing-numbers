import BookCrossing.K6.Exact.Search
import BookCrossing.K6.Exact.LV
/-! Created by `certificates/k6_exact/generate.py`. -/
namespace BookCrossing.K6.Exact
set_option Elab.async false
theorem a52_0 : part1 LV 52 110 0 2589 = true := by decide +kernel
theorem a52_2589 : part1 LV 52 110 2589 4374 = true := by decide +kernel
theorem a53_0 : part1 LV 53 109 0 4374 = true := by decide +kernel
end BookCrossing.K6.Exact
