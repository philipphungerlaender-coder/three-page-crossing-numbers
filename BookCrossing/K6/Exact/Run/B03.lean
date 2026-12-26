import BookCrossing.K6.Exact.Search
import BookCrossing.K6.Exact.LV
/-! Created by `certificates/k6_exact/generate.py`. -/
namespace BookCrossing.K6.Exact
set_option Elab.async false
theorem b5 : range2 LV 5 1 = true := by decide +kernel
theorem b6 : range2 LV 6 1 = true := by decide +kernel
theorem b7 : range2 LV 7 1 = true := by decide +kernel
end BookCrossing.K6.Exact
