import BookCrossing.K6.Exact.Lower
import BookCrossing.K6.Exact.Run.A00
import BookCrossing.K6.Exact.Run.A01
import BookCrossing.K6.Exact.Run.A02
import BookCrossing.K6.Exact.Run.A03
import BookCrossing.K6.Exact.Run.A04
import BookCrossing.K6.Exact.Run.A05
import BookCrossing.K6.Exact.Run.A06
import BookCrossing.K6.Exact.Run.A07
import BookCrossing.K6.Exact.Run.A08
import BookCrossing.K6.Exact.Run.A09
import BookCrossing.K6.Exact.Run.A10
import BookCrossing.K6.Exact.Run.A11
import BookCrossing.K6.Exact.Run.A12
import BookCrossing.K6.Exact.Run.A13
import BookCrossing.K6.Exact.Run.A14
import BookCrossing.K6.Exact.Run.A15
import BookCrossing.K6.Exact.Run.A16
import BookCrossing.K6.Exact.Run.A17
import BookCrossing.K6.Exact.Run.A18
import BookCrossing.K6.Exact.Run.A19
import BookCrossing.K6.Exact.Run.A20
import BookCrossing.K6.Exact.Run.A21
import BookCrossing.K6.Exact.Run.A22
import BookCrossing.K6.Exact.Run.B00
import BookCrossing.K6.Exact.Run.B01
import BookCrossing.K6.Exact.Run.B02
import BookCrossing.K6.Exact.Run.B03
import BookCrossing.K6.Exact.Run.B04
import BookCrossing.K6.Exact.Run.B05
import BookCrossing.K6.Exact.Run.B06
import BookCrossing.K6.Exact.Run.B07
import BookCrossing.K6.Exact.Run.B08
import BookCrossing.K6.Exact.Run.B09
import BookCrossing.K6.Exact.Run.B10
import BookCrossing.K6.Exact.Run.B11
import BookCrossing.K6.Exact.Run.B12
import BookCrossing.K6.Exact.Run.B13
/-! Created by `certificates/k6_exact/generate.py`. -/
namespace BookCrossing.K6.Exact
theorem parts : ∀ r, r < 70 → ∃ L, Parts r 0 L := by
  intro r hr
  match r, hr with
  | 0, _ => exact ⟨[4374], a0_0, rfl⟩
  | 1, _ => exact ⟨[4374], a1_0, rfl⟩
  | 2, _ => exact ⟨[4374], a2_0, rfl⟩
  | 3, _ => exact ⟨[4374], a3_0, rfl⟩
  | 4, _ => exact ⟨[4374], a4_0, rfl⟩
  | 5, _ => exact ⟨[4374], a5_0, rfl⟩
  | 6, _ => exact ⟨[4374], a6_0, rfl⟩
  | 7, _ => exact ⟨[4374], a7_0, rfl⟩
  | 8, _ => exact ⟨[4374], a8_0, rfl⟩
  | 9, _ => exact ⟨[4374], a9_0, rfl⟩
  | 10, _ => exact ⟨[4374], a10_0, rfl⟩
  | 11, _ => exact ⟨[4374], a11_0, rfl⟩
  | 12, _ => exact ⟨[4374], a12_0, rfl⟩
  | 13, _ => exact ⟨[4374], a13_0, rfl⟩
  | 14, _ => exact ⟨[4374], a14_0, rfl⟩
  | 15, _ => exact ⟨[4374], a15_0, rfl⟩
  | 16, _ => exact ⟨[4374], a16_0, rfl⟩
  | 17, _ => exact ⟨[4374], a17_0, rfl⟩
  | 18, _ => exact ⟨[4374], a18_0, rfl⟩
  | 19, _ => exact ⟨[4374], a19_0, rfl⟩
  | 20, _ => exact ⟨[4374], a20_0, rfl⟩
  | 21, _ => exact ⟨[4374], a21_0, rfl⟩
  | 22, _ => exact ⟨[4374], a22_0, rfl⟩
  | 23, _ => exact ⟨[4374], a23_0, rfl⟩
  | 24, _ => exact ⟨[4374], a24_0, rfl⟩
  | 25, _ => exact ⟨[4374], a25_0, rfl⟩
  | 26, _ => exact ⟨[4374], a26_0, rfl⟩
  | 27, _ => exact ⟨[4374], a27_0, rfl⟩
  | 28, _ => exact ⟨[4374], a28_0, rfl⟩
  | 29, _ => exact ⟨[4374], a29_0, rfl⟩
  | 30, _ => exact ⟨[2098, 4374], a30_0, a30_2098, rfl⟩
  | 31, _ => exact ⟨[2859, 4374], a31_0, a31_2859, rfl⟩
  | 32, _ => exact ⟨[1773, 1860, 2105, 2212, 2213, 2454, 2455, 2456, 2616, 2698, 2699, 3406, 3568, 4374], a32_0, a32_1773, a32_1860, a32_2105, a32_2212, a32_2213, a32_2454, a32_2455, a32_2456, a32_2616, a32_2698, a32_2699, a32_3406, a32_3568, rfl⟩
  | 33, _ => exact ⟨[4374], a33_0, rfl⟩
  | 34, _ => exact ⟨[4374], a34_0, rfl⟩
  | 35, _ => exact ⟨[4374], a35_0, rfl⟩
  | 36, _ => exact ⟨[4374], a36_0, rfl⟩
  | 37, _ => exact ⟨[4374], a37_0, rfl⟩
  | 38, _ => exact ⟨[4374], a38_0, rfl⟩
  | 39, _ => exact ⟨[4374], a39_0, rfl⟩
  | 40, _ => exact ⟨[4374], a40_0, rfl⟩
  | 41, _ => exact ⟨[4374], a41_0, rfl⟩
  | 42, _ => exact ⟨[4374], a42_0, rfl⟩
  | 43, _ => exact ⟨[4374], a43_0, rfl⟩
  | 44, _ => exact ⟨[4374], a44_0, rfl⟩
  | 45, _ => exact ⟨[4374], a45_0, rfl⟩
  | 46, _ => exact ⟨[4374], a46_0, rfl⟩
  | 47, _ => exact ⟨[4374], a47_0, rfl⟩
  | 48, _ => exact ⟨[4374], a48_0, rfl⟩
  | 49, _ => exact ⟨[4374], a49_0, rfl⟩
  | 50, _ => exact ⟨[4374], a50_0, rfl⟩
  | 51, _ => exact ⟨[2432, 2438, 2456, 4374], a51_0, a51_2432, a51_2438, a51_2456, rfl⟩
  | 52, _ => exact ⟨[2589, 4374], a52_0, a52_2589, rfl⟩
  | 53, _ => exact ⟨[4374], a53_0, rfl⟩
  | 54, _ => exact ⟨[134, 620, 2266, 4374], a54_0, a54_134, a54_620, a54_2266, rfl⟩
  | 55, _ => exact ⟨[4374], a55_0, rfl⟩
  | 56, _ => exact ⟨[4047, 4374], a56_0, a56_4047, rfl⟩
  | 57, _ => exact ⟨[4374], a57_0, rfl⟩
  | 58, _ => exact ⟨[4374], a58_0, rfl⟩
  | 59, _ => exact ⟨[4374], a59_0, rfl⟩
  | 60, _ => exact ⟨[4374], a60_0, rfl⟩
  | 61, _ => exact ⟨[3163, 4374], a61_0, a61_3163, rfl⟩
  | 62, _ => exact ⟨[4374], a62_0, rfl⟩
  | 63, _ => exact ⟨[4374], a63_0, rfl⟩
  | 64, _ => exact ⟨[4374], a64_0, rfl⟩
  | 65, _ => exact ⟨[4374], a65_0, rfl⟩
  | 66, _ => exact ⟨[4374], a66_0, rfl⟩
  | 67, _ => exact ⟨[4374], a67_0, rfl⟩
  | 68, _ => exact ⟨[4374], a68_0, rfl⟩
  | 69, _ => exact ⟨[4374], a69_0, rfl⟩
  | r + 70, h => exact absurd h (by omega)
theorem ranges : Ranges LV 0 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 4, 4, 4, 5, 5, 5, 9, 18, 27, 39, 40, 53, 61, 31] :=
  ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b15, b17, b19, b21, b23, b25, b27, b29, b31, b34, b38, b42, b46, b51, b56, b61, b70, b88, b115, b154, b194, b247, b308, (by decide +kernel : LV.length ≤ 339)⟩
end BookCrossing.K6.Exact
