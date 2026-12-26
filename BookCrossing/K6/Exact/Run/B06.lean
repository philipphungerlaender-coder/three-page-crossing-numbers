import BookCrossing.K6.Exact.Search
import BookCrossing.K6.Exact.LV
/-! Created by `certificates/k6_exact/generate.py`. -/
namespace BookCrossing.K6.Exact
set_option Elab.async false
theorem b17 : range2 LV 17 2 = true := by decide +kernel
theorem b19 : range2 LV 19 2 = true := by decide +kernel
theorem b21 : range2 LV 21 2 = true := by decide +kernel
end BookCrossing.K6.Exact
