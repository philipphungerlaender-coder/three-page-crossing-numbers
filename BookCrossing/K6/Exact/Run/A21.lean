import BookCrossing.K6.Exact.Search
import BookCrossing.K6.Exact.LV
/-! Created by `certificates/k6_exact/generate.py`. -/
namespace BookCrossing.K6.Exact
set_option Elab.async false
theorem a62_0 : part1 LV 62 39 0 4374 = true := by decide +kernel
theorem a63_0 : part1 LV 63 5 0 4374 = true := by decide +kernel
theorem a64_0 : part1 LV 64 3 0 4374 = true := by decide +kernel
theorem a65_0 : part1 LV 65 4 0 4374 = true := by decide +kernel
end BookCrossing.K6.Exact
