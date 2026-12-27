import BookCrossing.Near.Global
import BookCrossing.Optimal.Main
/-!
# There is an optimal drawing that is close to the construction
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

/-- **For all large `m` and `n` there is a drawing with the smallest number of crossings that is close to the construction.** -/
theorem optimal_close (L : Nat) : ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → ∃ (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat),
    (∀ D' : BookDrawing m n 3, crossings D ≤ crossings D') ∧ Close L ((m + 2) / 3) ((n + 2) / 3) D sb sa := by
  obtain ⟨L', N1, h1⟩ := close_of_optimal L
  obtain ⟨N2, h2⟩ := exists_regular L'
  refine ⟨3 * (N1 + N2), fun m n hm hn => ?_⟩
  obtain ⟨D0, h0⟩ := exists_optimal (drawing m n)
  obtain ⟨D, sb, sa, e, hG⟩ := h2 m n ((m + 2) / 3) ((n + 2) / 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) D0 (Nat.le_trans (h0 _) (drawing_crossings m n))
  have hD : ∀ D' : BookDrawing m n 3, crossings D ≤ crossings D' := fun D' => by rw [e]; exact h0 D'
  exact ⟨D, sb, sa, hD, h1 m n ((m + 2) / 3) ((n + 2) / 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) D sb sa hD hG⟩
end BookCrossing.Stable
