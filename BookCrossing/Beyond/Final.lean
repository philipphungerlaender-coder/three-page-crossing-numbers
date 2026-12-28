import BookCrossing.Beyond.Narrow
/-! **More than two thirds for all numbers of pages:** the three cases together, first for two parts of the same size `k ρ`, then for all large parts. -/
namespace BookCrossing.Beyond
open BookCrossing.Every BookCrossing.Order

theorem gain_mono {D D' X R : Nat} (h : D ≤ D') (h1 : (2 * D + 1) * R ≤ 12 * D * X) : (2 * D' + 1) * R ≤ 12 * D' * X := by
  rcases Nat.eq_zero_or_pos D with h0 | h0
  · subst h0
    have : R = 0 := by omega
    rw [this, Nat.mul_zero]; exact Nat.zero_le _
  · apply Nat.le_of_mul_le_mul_left _ h0
    have h2 := Nat.mul_le_mul_left D' h1
    have h3 := Nat.mul_le_mul_right R h
    have e1 : D' * ((2 * D + 1) * R) = 2 * (D * D' * R) + D' * R := by grind
    have e2 : D * ((2 * D' + 1) * R) = 2 * (D * D' * R) + D * R := by grind
    have e3 : D' * (12 * D * X) = D * (12 * D' * X) := by grind
    omega

/-- **Two parts of the same size `k ρ`,** where `ρ` does not depend on `k`. -/
theorem exists_gain : ∃ D ρ k₀ : Nat, 0 < D ∧ 0 < ρ ∧ 2 ≤ k₀ ∧ ∀ (β : Nat → Nat) (cl : Nat → Nat → Nat) (k N : Nat), k₀ ≤ k → N = k * ρ → Config β cl k N →
    (2 * D + 1) * (ρ * ρ * (N * N)) ≤ 12 * D * TG cl k (2 * N) := by
  -- the constants of the three cases
  obtain ⟨D₁, hD₁⟩ : ∃ D₁ : Nat, D₁ = 167776256 := ⟨_, rfl⟩
  obtain ⟨Λ₁, hΛ₁⟩ : ∃ Λ₁, Λ₁ = 30 * D₁ := ⟨_, rfl⟩
  obtain ⟨P₁, hP₁⟩ : ∃ P₁, P₁ = 16 * Λ₁ := ⟨_, rfl⟩
  obtain ⟨w₁, hw₁⟩ : ∃ w₁, w₁ = D₁ * (P₁ * P₁ * P₁) := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M₂ : Nat, M₂ = 131072 := ⟨_, rfl⟩
  obtain ⟨D₂, hD₂⟩ : ∃ D₂, D₂ = 8 * (M₂ * M₂ * M₂) := ⟨_, rfl⟩
  obtain ⟨Λ₂, hΛ₂⟩ : ∃ Λ₂, Λ₂ = 6 * D₂ := ⟨_, rfl⟩
  obtain ⟨P₂, hP₂⟩ : ∃ P₂, P₂ = 16 * Λ₂ := ⟨_, rfl⟩
  obtain ⟨w₂, hw₂⟩ : ∃ w₂, w₂ = 1013760 * (P₂ * P₂ * P₂) := ⟨_, rfl⟩
  obtain ⟨Λ₄, hΛ₄⟩ : ∃ Λ₄, Λ₄ = 253440 * (P₂ * P₂ * P₂) := ⟨_, rfl⟩
  obtain ⟨M₃, hM₃⟩ : ∃ M₃, M₃ = 256 * Λ₄ := ⟨_, rfl⟩
  obtain ⟨D₃, hD₃⟩ : ∃ D₃, D₃ = 8 * (M₃ * M₃ * M₃) := ⟨_, rfl⟩
  obtain ⟨Λ₃, hΛ₃⟩ : ∃ Λ₃, Λ₃ = 6 * D₃ := ⟨_, rfl⟩
  obtain ⟨P₃, hP₃⟩ : ∃ P₃, P₃ = 16 * Λ₃ := ⟨_, rfl⟩
  have q2 : 4 ≤ M₂ * M₂ * M₂ := by rw [hM₂]; decide
  have q3 : 0 < P₂ * P₂ * P₂ := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have q4 : 0 < M₃ * M₃ * M₃ := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  -- the number of edges at a vertex on one page
  obtain ⟨B, hB⟩ : ∃ B, B = 80 * D₁ + 32 * Λ₁ * (P₁ * P₁) + 16 * D₂ + 32 * Λ₂ * (P₂ * P₂) + 16 * D₃ + 32 * Λ₃ * (P₃ * P₃) + 2048 * Λ₄ + 2 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = M₂ * (M₃ * (P₁ * (P₂ * P₃))) := ⟨_, rfl⟩
  have hF0 : 0 < F := by
    rw [hF]
    exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))))
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 16 * (F * B) := ⟨_, rfl⟩
  have hBρ : B ≤ ρ := by have := Nat.le_mul_of_pos_left B hF0; omega
  -- the smallest number of pages
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ = 8 * Λ₁ * (P₁ * P₁ * P₁) * (32 * Λ₁ * (P₁ * P₁ * P₁)) + 8 * Λ₂ * (P₂ * P₂ * P₂) * (32 * Λ₂ * (P₂ * P₂ * P₂)) + 8 * Λ₃ * (P₃ * P₃ * P₃) * (32 * Λ₃ * (P₃ * P₃ * P₃)) +
    P₁ * D₁ + w₁ * w₁ + 253440 * (P₂ * P₂ * P₂) * w₂ + 512 * Λ₄ + 2 := ⟨_, rfl⟩
  refine ⟨D₁ + D₂ + D₃, ρ, k₀, by omega, by omega, by omega, fun β cl k N hk hN hK => ?_⟩
  have hN0 : 0 < N := by rw [hN]; exact Nat.mul_pos (by omega) (by omega)
  rcases Nat.lt_or_ge (ρ * ρ * (N * N)) (TG cl k (2 * N)) with hcr | hcr
  · have h1 := Nat.mul_le_mul_left (12 * (D₁ + D₂ + D₃)) (Nat.le_of_lt hcr)
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) h1
  obtain ⟨s, s1, s2, s3⟩ := exists_scale hK.le hK.per hK.cnt hN0
  rcases Nat.lt_or_ge s (2560 * ρ) with c1 | c1
  · -- the narrow case
    have hS : P₁ * (2 * (k * (16 * (M₂ * (M₃ * (P₂ * P₃)) * B)))) = 2 * N := by rw [hN, hρ, hF]; grind
    have he := kept_edges hK hP₁ (by omega) hS hN hN0 (by omega) (by omega) hcr
    exact gain_mono (by omega) (narrow hK hD₁ (by omega) hρ hN hS s2 (by omega) (by omega) (by omega) (by omega) hw₁ (by omega) he hcr)
  rcases Nat.lt_or_ge N (Λ₄ * s) with c2 | c2
  · -- the tall case
    have hS : P₃ * (2 * (k * (16 * (M₂ * (M₃ * (P₁ * P₂)) * B)))) = 2 * N := by rw [hN, hρ, hF]; grind
    have he := kept_edges hK hP₃ (by omega) hS hN hN0 (by omega) (by omega) hcr
    have hd := tall hK hN hN0 (by omega) s2 s3 (Nat.le_of_lt c2) (by omega) (by omega) hcr
    rw [← hM₃] at hd
    refine gain_mono (by omega) (deficit_end hK (Λ' := M₃) (τ := 4 * (M₂ * (P₁ * (P₂ * P₃)) * B)) ?_ hD₃ (Nat.le_of_eq hΛ₃.symm) (by omega) hN hN0 he (Nat.le_trans hd (Nat.mul_le_mul_left _ (missing_kept _ _ _))))
    rw [hρ, hF]; grind
  · -- the wide case
    have hS : P₂ * (2 * (k * (16 * (M₂ * (M₃ * (P₁ * P₃)) * B)))) = 2 * N := by rw [hN, hρ, hF]; grind
    have he := kept_edges hK hP₂ (by omega) hS hN hN0 (by omega) (by omega) hcr
    have hd := wide hK (by omega) hN hN0 hS (by omega) s2 s3 (by omega) (by omega) c1 (Nat.le_of_eq hw₂.symm) (by omega) (by rw [← hΛ₄]; exact c2) he hcr
    rw [← hM₂] at hd
    refine gain_mono (by omega) (deficit_end hK (Λ' := M₂) (τ := 4 * (M₃ * (P₁ * (P₂ * P₃)) * B)) ?_ hD₂ (Nat.le_of_eq hΛ₂.symm) (by omega) hN hN0 he hd)
    rw [hρ, hF]; grind
end BookCrossing.Beyond
