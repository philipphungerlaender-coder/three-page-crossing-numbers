import BookCrossing.K6.Exact.Search
import BookCrossing.K6.Exact.LV
/-! Created by `certificates/k6_exact/generate.py`. -/
namespace BookCrossing.K6.Exact
set_option Elab.async false
theorem a56_0 : part1 LV 56 13 0 4047 = true := by decide +kernel
theorem a56_4047 : part1 LV 56 13 4047 4374 = true := by decide +kernel
theorem a57_0 : part1 LV 57 123 0 4374 = true := by decide +kernel
theorem a58_0 : part1 LV 58 83 0 4374 = true := by decide +kernel
end BookCrossing.K6.Exact
