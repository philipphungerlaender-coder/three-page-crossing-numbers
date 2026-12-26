import BookCrossing.K6.Exact.Search
import BookCrossing.K6.Exact.LV
/-! Created by `certificates/k6_exact/generate.py`. -/
namespace BookCrossing.K6.Exact
set_option Elab.async false
theorem b154 : range2 LV 154 40 = true := by decide +kernel
theorem b194 : range2 LV 194 53 = true := by decide +kernel
theorem b247 : range2 LV 247 61 = true := by decide +kernel
end BookCrossing.K6.Exact
