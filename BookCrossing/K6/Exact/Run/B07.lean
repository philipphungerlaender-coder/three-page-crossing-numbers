import BookCrossing.K6.Exact.Search
import BookCrossing.K6.Exact.LV
/-! Created by `certificates/k6_exact/generate.py`. -/
namespace BookCrossing.K6.Exact
set_option Elab.async false
theorem b23 : range2 LV 23 2 = true := by decide +kernel
theorem b25 : range2 LV 25 2 = true := by decide +kernel
theorem b27 : range2 LV 27 2 = true := by decide +kernel
end BookCrossing.K6.Exact
