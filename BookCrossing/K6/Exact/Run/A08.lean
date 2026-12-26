import BookCrossing.K6.Exact.Search
import BookCrossing.K6.Exact.LV
/-! Created by `certificates/k6_exact/generate.py`. -/
namespace BookCrossing.K6.Exact
set_option Elab.async false
theorem a32_2456 : part1 LV 32 44 2456 2616 = true := by decide +kernel
theorem a32_2616 : part1 LV 32 44 2616 2698 = true := by decide +kernel
end BookCrossing.K6.Exact
