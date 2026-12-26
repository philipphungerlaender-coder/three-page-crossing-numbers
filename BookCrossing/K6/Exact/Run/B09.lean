import BookCrossing.K6.Exact.Search
import BookCrossing.K6.Exact.LV
/-! Created by `certificates/k6_exact/generate.py`. -/
namespace BookCrossing.K6.Exact
set_option Elab.async false
theorem b38 : range2 LV 38 4 = true := by decide +kernel
theorem b42 : range2 LV 42 4 = true := by decide +kernel
theorem b46 : range2 LV 46 5 = true := by decide +kernel
end BookCrossing.K6.Exact
