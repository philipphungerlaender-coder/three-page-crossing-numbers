import BookCrossing.K6.Exact.Search
import BookCrossing.K6.Exact.LV
/-! Created by `certificates/k6_exact/generate.py`. -/
namespace BookCrossing.K6.Exact
set_option Elab.async false
theorem b12 : range2 LV 12 1 = true := by decide +kernel
theorem b13 : range2 LV 13 2 = true := by decide +kernel
theorem b15 : range2 LV 15 2 = true := by decide +kernel
end BookCrossing.K6.Exact
