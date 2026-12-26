import BookCrossing.K6.Exact.Search
import BookCrossing.K6.Exact.LV
/-! Created by `certificates/k6_exact/generate.py`. -/
namespace BookCrossing.K6.Exact
set_option Elab.async false
theorem b308 : range2 LV 308 31 = true := by decide +kernel
end BookCrossing.K6.Exact
