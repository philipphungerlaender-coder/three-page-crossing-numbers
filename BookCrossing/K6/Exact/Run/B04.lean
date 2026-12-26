import BookCrossing.K6.Exact.Search
import BookCrossing.K6.Exact.LV
/-! Created by `certificates/k6_exact/generate.py`. -/
namespace BookCrossing.K6.Exact
set_option Elab.async false
theorem b8 : range2 LV 8 1 = true := by decide +kernel
theorem b9 : range2 LV 9 1 = true := by decide +kernel
theorem b10 : range2 LV 10 1 = true := by decide +kernel
theorem b11 : range2 LV 11 1 = true := by decide +kernel
end BookCrossing.K6.Exact
