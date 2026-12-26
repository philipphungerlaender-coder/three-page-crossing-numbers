import BookCrossing.K6.Exact.Search
import BookCrossing.K6.Exact.LV
/-! Created by `certificates/k6_exact/generate.py`. -/
namespace BookCrossing.K6.Exact
set_option Elab.async false
theorem a32_2455 : part1 LV 32 44 2455 2456 = true := by decide +kernel
end BookCrossing.K6.Exact
