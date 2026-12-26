import BookCrossing.K6.Exact.Search
import BookCrossing.K6.Exact.LV
/-! Created by `certificates/k6_exact/generate.py`. -/
namespace BookCrossing.K6.Exact
set_option Elab.async false
theorem b3 : range2 LV 3 1 = true := by decide +kernel
theorem b4 : range2 LV 4 1 = true := by decide +kernel
end BookCrossing.K6.Exact
