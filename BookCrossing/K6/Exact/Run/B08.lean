import BookCrossing.K6.Exact.Search
import BookCrossing.K6.Exact.LV
/-! Created by `certificates/k6_exact/generate.py`. -/
namespace BookCrossing.K6.Exact
set_option Elab.async false
theorem b29 : range2 LV 29 2 = true := by decide +kernel
theorem b31 : range2 LV 31 3 = true := by decide +kernel
theorem b34 : range2 LV 34 4 = true := by decide +kernel
end BookCrossing.K6.Exact
