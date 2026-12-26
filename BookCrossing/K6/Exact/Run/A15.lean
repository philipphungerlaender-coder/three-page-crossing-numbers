import BookCrossing.K6.Exact.Search
import BookCrossing.K6.Exact.LV
/-! Created by `certificates/k6_exact/generate.py`. -/
namespace BookCrossing.K6.Exact
set_option Elab.async false
theorem a51_2438 : part1 LV 51 132 2438 2456 = true := by decide +kernel
theorem a51_2456 : part1 LV 51 132 2456 4374 = true := by decide +kernel
end BookCrossing.K6.Exact
