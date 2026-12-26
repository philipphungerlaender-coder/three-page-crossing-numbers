import BookCrossing.K6.Exact.Search
import BookCrossing.K6.Exact.LV
/-! Created by `certificates/k6_exact/generate.py`. -/
namespace BookCrossing.K6.Exact
set_option Elab.async false
theorem b70 : range2 LV 70 18 = true := by decide +kernel
theorem b88 : range2 LV 88 27 = true := by decide +kernel
theorem b115 : range2 LV 115 39 = true := by decide +kernel
end BookCrossing.K6.Exact
