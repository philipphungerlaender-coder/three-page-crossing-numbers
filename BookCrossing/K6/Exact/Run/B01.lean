import BookCrossing.K6.Exact.Search
import BookCrossing.K6.Exact.LV
/-! Created by `certificates/k6_exact/generate.py`. -/
namespace BookCrossing.K6.Exact
set_option Elab.async false
theorem b1 : range2 LV 1 1 = true := by decide +kernel
theorem b2 : range2 LV 2 1 = true := by decide +kernel
end BookCrossing.K6.Exact
