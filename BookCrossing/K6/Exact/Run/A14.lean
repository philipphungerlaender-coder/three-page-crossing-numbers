import BookCrossing.K6.Exact.Search
import BookCrossing.K6.Exact.LV
/-! Created by `certificates/k6_exact/generate.py`. -/
namespace BookCrossing.K6.Exact
set_option Elab.async false
theorem a51_0 : part1 LV 51 132 0 2432 = true := by decide +kernel
theorem a51_2432 : part1 LV 51 132 2432 2438 = true := by decide +kernel
end BookCrossing.K6.Exact
