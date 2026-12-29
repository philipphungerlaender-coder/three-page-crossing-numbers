import BookCrossing.K5.Eight.Main
import BookCrossing.K6.Exact.Main
import BookCrossing.Averaging
import BookCrossing.Flag.Main
/-!
Lower bounds for `K_{8,4}`, `K_{8,5}` and `K_{8,6}`. The first one follows from `K_{6,4}` by averaging, the second one from the lists of eight types for `K_{5,8}`, and the third one is the bound for `K_{6,8}`.
-/
namespace BookCrossing.K8
open BookCrossing BookCrossing.Check

/-- the bound for `K_{6,n}` -/
theorem six {n : Nat} (hn : 1 ≤ n) (D : BookDrawing 6 n 3) : 3 * ((n - 1) * (n - 2) / 6) ≤ crossings D + K6.Exact.gain n :=
  K6.Exact.lower_exact hn (K6.Exact.lower_drawing K6.Exact.claim_all hn D)
theorem few4 (D : BookDrawing 8 4 3) : 4 ≤ crossings D := by
  have h6 : ∀ D : BookDrawing 6 4 3, 1 * (6 * (6 - 1)) * 2 ≤ 30 * crossings D + 0 * (6 * (6 - 1)) * 0 := fun D => by
    have h : 3 ≤ crossings D + 1 := six (by decide) D
    omega
  have h7 : ∀ D : BookDrawing 7 4 3, 1 * (7 * (7 - 1)) * 2 ≤ 30 * crossings D + 0 * (7 * (7 - 1)) * 0 := averaging (by decide) h6
  have h8 : 1 * (8 * 7) * 2 ≤ 30 * crossings D + 0 * (8 * 7) * 0 := averaging (by decide) h7 D
  omega
theorem few5 (D : BookDrawing 8 5 3) : 11 ≤ crossings D := by
  obtain ⟨T, h1, h2⟩ := exists_types_pairs (by decide) 8 (Flag.other D)
  have h3 := K5.Eight.eight T h1
  rw [Flag.crossings_other] at h2
  omega
theorem few6 (D : BookDrawing 8 6 3) : 20 ≤ crossings D := by
  have h : 21 ≤ crossings (Flag.other D) + 1 := six (by decide) (Flag.other D)
  rw [Flag.crossings_other] at h
  omega
end BookCrossing.K8
