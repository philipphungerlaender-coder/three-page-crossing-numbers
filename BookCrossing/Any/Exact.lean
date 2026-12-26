import BookCrossing.Any.Global
import BookCrossing.Any.Optimal
import BookCrossing.Any.Step5
/-!
# The three-page crossing number of `K_{m,n}` for all large `m` and `n`

* `exact_wide`: If `m` is divisible by 3 and `n ≥ 20 m`, the construction is optimal, for all large `m`.
* `lower_bound_all`: For all large `m` and `n`, no drawing has fewer than `U - 4000 (m + n)³ / (m n)` crossings, where `U` is the number of crossings of the construction.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Flag

/-- there is a drawing with the smallest number of crossings -/
theorem exists_optimal {m n : Nat} (D : BookDrawing m n 3) : ∃ D0 : BookDrawing m n 3, ∀ D' : BookDrawing m n 3, crossings D0 ≤ crossings D' := by
  have ex : ∀ k : Nat, ∀ D : BookDrawing m n 3, crossings D ≤ k → ∃ D0 : BookDrawing m n 3, ∀ D' : BookDrawing m n 3, crossings D0 ≤ crossings D' := by
    intro k
    induction k with
    | zero => exact fun D hD => ⟨D, fun D' => Nat.le_trans hD (Nat.zero_le _)⟩
    | succ k ih =>
      intro D hD
      by_cases g : ∃ D' : BookDrawing m n 3, crossings D' ≤ k
      · obtain ⟨D', hD'⟩ := g; exact ih D' hD'
      · exact ⟨D, fun D' => by
          rcases Nat.lt_or_ge k (crossings D') with r | r
          · omega
          · exact absurd ⟨D', r⟩ g⟩
  exact ex _ D (Nat.le_refl _)

/-- Every number of crossings that is minimal belongs to a drawing that is close to the normal drawing. -/
theorem optimal_near (L : Nat) : ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → ∃ (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat),
    (∀ D' : BookDrawing m n 3, crossings D ≤ crossings D') ∧ NearAny L ((m + 2) / 3) ((n + 2) / 3) D sb sa := by
  obtain ⟨L', N1, h1⟩ := near_of_optimal_any L
  obtain ⟨N2, h2⟩ := exists_global_any L'
  refine ⟨3 * (N1 + N2), fun m n hm hn => ?_⟩
  obtain ⟨D0, h0⟩ := exists_optimal (drawing m n)
  obtain ⟨D, sb, sa, e, hG⟩ := h2 m n ((m + 2) / 3) ((n + 2) / 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) D0 (Nat.le_trans (h0 _) (drawing_crossings m n))
  have hD : ∀ D' : BookDrawing m n 3, crossings D ≤ crossings D' := fun D' => by rw [e]; exact h0 D'
  exact ⟨D, sb, sa, hD, h1 m n ((m + 2) / 3) ((n + 2) / 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) D sb sa hD hG⟩

/-- **The exact value if `m` is divisible by 3 and `n ≥ 20 m`.** -/
theorem exact_wide : ∃ N : Nat, ∀ m n : Nat, N ≤ m → m % 3 = 0 → 20 * m ≤ n → IsBookCrossingNumber m n 3 ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6)) := by
  obtain ⟨N, h⟩ := optimal_near 1000000
  refine ⟨N + 3000, fun m n hm hm3 hn => ?_⟩
  obtain ⟨D, sb, sa, hD, hN⟩ := h m n (by omega) (by omega)
  have k := hN.exact (Nat.le_refl _) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨⟨drawing m n, Nat.le_antisymm (drawing_crossings m n) (Nat.le_trans k (hD _))⟩, fun D' => Nat.le_trans k (hD D')⟩

/-- **The lower bound for all large `m` and `n`.** -/
theorem lower_bound_all : ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → ∀ D : BookDrawing m n 3,
    (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) * (m * n) ≤ crossings D * (m * n) + 4000 * ((m + n) * (m + n) * (m + n)) := by
  obtain ⟨N, h⟩ := optimal_near 1000000
  refine ⟨N + 3000, fun m n hm hn D' => ?_⟩
  obtain ⟨D, sb, sa, hD, hN⟩ := h m n (by omega) (by omega)
  have k := hN.general (Nat.le_refl _) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact Nat.le_trans k (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hD D')) _)
end BookCrossing.Stable
