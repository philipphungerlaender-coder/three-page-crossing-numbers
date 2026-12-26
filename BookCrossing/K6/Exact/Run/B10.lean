import BookCrossing.K6.Exact.Search
import BookCrossing.K6.Exact.LV
/-! Created by `certificates/k6_exact/generate.py`. -/
namespace BookCrossing.K6.Exact
set_option Elab.async false
theorem b51 : range2 LV 51 5 = true := by decide +kernel
theorem b56 : range2 LV 56 5 = true := by decide +kernel
theorem b61 : range2 LV 61 9 = true := by decide +kernel
end BookCrossing.K6.Exact
