import BookCrossing.Beyond.Pages
/-! If many vertices have too few edges on many pages, then the lower bound improves. This is the case if the vertices of both kinds form long blocks. -/
namespace BookCrossing.Beyond
open BookCrossing.Every BookCrossing.Order

theorem cube_line (τ a : Nat) : 3 * (τ * τ) * a ≤ a * a * a + 2 * (τ * τ * τ) := by
  rcases Nat.le_total τ a with h | h
  · obtain ⟨b, rfl⟩ : ∃ b, a = τ + b := ⟨a - τ, by omega⟩
    have : (τ + b) * (τ + b) * (τ + b) + 2 * (τ * τ * τ) = 3 * (τ * τ) * (τ + b) + b * b * (3 * τ + b) := by grind
    omega
  · obtain ⟨b, rfl⟩ : ∃ b, τ = a + b := ⟨τ - a, by omega⟩
    have : a * a * a + 2 * ((a + b) * (a + b) * (a + b)) = 3 * ((a + b) * (a + b)) * a + b * b * (3 * a + 2 * b) := by grind
    omega
theorem gam_pages {k N ρ : Nat} (hN : N = k * ρ) : k * (2 * N * (6 * gam ρ ρ)) = 2 * (N * N) * ((ρ + 1) * (2 * ρ + 1)) := by
  rw [squares, show N * N = k * ρ * N by rw [← hN]]; grind
/-- the edges that are missing at the vertices, on all pages -/
def missing (L k ρ : Nat) (F : Nat → Nat → Nat → Nat) : Nat := sumN k fun c => sumN L fun z => ρ - degree L (F c) z
/-- the surplus of edges -/
def surplus (L k ρ : Nat) (F : Nat → Nat → Nat → Nat) : Nat := sumN k fun c => sumN L fun z => degree L (F c) z - ρ
theorem missing_surplus (L k ρ : Nat) (F : Nat → Nat → Nat → Nat) : (sumN k fun c => N2 L (F c)) + missing L k ρ F = k * (L * ρ) + surplus L k ρ F := by
  unfold missing surplus N2
  rw [← sumN_add, ← sumN_const, ← sumN_add]
  refine sumN_congr fun c _ => ?_
  rw [← sumN_add, ← sumN_const, ← sumN_add]
  exact sumN_congr fun z _ => by show degree L (F c) z + _ = _; omega

section
variable {β : Nat → Nat} {cl : Nat → Nat → Nat} {k N : Nat} (hK : Config β cl k N)
include hK
theorem deficit_end {Λ' τ D Λ P S ρ : Nat} (hτ : ρ = 4 * Λ' * τ) (hD : D = 8 * (Λ' * Λ' * Λ')) (h1 : 6 * D ≤ Λ) (h2 : 16 * D ≤ ρ) (hN : N = k * ρ) (hN0 : 0 < N)
    (he : Λ * (2 * (N * N)) ≤ Λ * (sumN k fun c => N2 (2 * N) (kept cl N S P c)) + N * N) (hd : N * N ≤ Λ' * missing (2 * N) k ρ (kept cl N S P)) :
    (2 * D + 1) * (ρ * ρ * (N * N)) ≤ 12 * D * TG cl k (2 * N) := by
  have hρ : 0 < ρ := by
    rcases Nat.eq_zero_or_pos ρ with h | h
    · subst h; omega
    · exact h
  -- the gain
  have a1 := sumN_le (n := k) fun c _ => deficit_gain (kept_clean hK S P c) ρ
  rw [sumN_add, sumN_add, sumN_mul, sumN_mul, sumN_mul, sumN_const] at a1
  have a2 : (sumN k fun c => X (kept cl N S P c) (2 * N)) ≤ TG cl k (2 * N) := by
    rw [← pages_crossings]; exact sumN_le fun c _ => kept_X S P c
  have a3 := gam_pages hN
  have a4 : 3 * (τ * τ) * missing (2 * N) k ρ (kept cl N S P) ≤ (sumN k fun c => sumN (2 * N) fun z => (ρ - degree (2 * N) (kept cl N S P c) z) * (ρ - degree (2 * N) (kept cl N S P c) z) * (ρ - degree (2 * N) (kept cl N S P c) z)) + k * (2 * N * (2 * (τ * τ * τ))) := by
    unfold missing
    rw [← sumN_mul, ← sumN_const k (2 * N * (2 * (τ * τ * τ))), ← sumN_add]
    refine sumN_le fun c _ => ?_
    rw [← sumN_mul, ← sumN_const (2 * N) (2 * (τ * τ * τ)), ← sumN_add]
    exact sumN_le fun z _ => cube_line τ _
  generalize (sumN k fun c => sumN (2 * N) fun z => (ρ - degree (2 * N) (kept cl N S P c) z) * (ρ - degree (2 * N) (kept cl N S P c) z) * (ρ - degree (2 * N) (kept cl N S P c) z)) = C at *
  generalize missing (2 * N) k ρ (kept cl N S P) = M at *
  generalize (sumN k fun c => N2 (2 * N) (kept cl N S P c)) = E at *
  generalize (sumN k fun c => X (kept cl N S P c) (2 * N)) = X' at *
  generalize TG cl k (2 * N) = X at *
  -- the cubes
  have b1 : ρ * ρ * (N * N) ≤ D * C := by
    have c1 := Nat.mul_le_mul_left (3 * (τ * τ)) hd
    have c2 := Nat.mul_le_mul_left Λ' a4
    have c3 : Λ' * (k * (2 * N * (2 * (τ * τ * τ)))) = τ * τ * (N * N) := by
      rw [show N * N = k * ρ * N by rw [← hN], hτ]; grind
    have c4 : 2 * (τ * τ * (N * N)) ≤ Λ' * C := by
      rw [Nat.mul_add, c3] at c2
      have e1 : 3 * (τ * τ) * (Λ' * M) = Λ' * (3 * (τ * τ) * M) := by grind
      have e2 : 3 * (τ * τ) * (N * N) = 3 * (τ * τ * (N * N)) := by grind
      omega
    have c5 := Nat.mul_le_mul_left (8 * (Λ' * Λ')) c4
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans c5 (Nat.le_of_eq ?_))
    · rw [hτ]; grind
    · rw [hD]; grind
  -- the edges that we lose
  have b2 : 6 * D * (2 * (N * N)) ≤ 6 * D * E + N * N := by
    rcases Nat.le_total (2 * (N * N)) E with h | h
    · have := Nat.mul_le_mul_left (6 * D) h; omega
    · obtain ⟨d, hd⟩ : ∃ d, 2 * (N * N) = E + d := ⟨2 * (N * N) - E, by omega⟩
      rw [hd] at he ⊢
      rw [Nat.mul_add] at he ⊢
      have := Nat.mul_le_mul_right d h1
      omega
  have b3 := Nat.mul_le_mul_left (ρ * ρ) b2
  have b4 := Nat.mul_le_mul_left (2 * D) (Nat.le_trans a1 (Nat.add_le_add_right (Nat.mul_le_mul_left 12 a2) _))
  have b5 := Nat.mul_le_mul_right (ρ * (N * N)) h2
  have b6 : D * (N * N) ≤ D * ρ * (N * N) := by
    have := Nat.mul_le_mul_right (D * (N * N)) hρ
    refine Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans this (Nat.le_of_eq (by grind)))
  have e1 : 2 * D * (12 * X + k * (6 * (2 * N * gam ρ ρ))) = 24 * (D * X) + 8 * (D * (ρ * ρ * (N * N))) + 12 * (D * ρ * (N * N)) + 4 * (D * (N * N)) := by
    rw [show k * (6 * (2 * N * gam ρ ρ)) = k * (2 * N * (6 * gam ρ ρ)) by grind, a3]; grind
  have e2 : 2 * D * (3 * (ρ * ρ) * E + 2 * C) = ρ * ρ * (6 * D * E) + 4 * (D * C) := by grind
  have e3 : ρ * ρ * (6 * D * E + N * N) = ρ * ρ * (6 * D * E) + ρ * ρ * (N * N) := Nat.mul_add _ _ _
  have e4 : ρ * ρ * (6 * D * (2 * (N * N))) = 12 * (D * (ρ * ρ * (N * N))) := by grind
  have e5 : 16 * D * (ρ * (N * N)) = 16 * (D * ρ * (N * N)) := by grind
  have e6 : ρ * (ρ * (N * N)) = ρ * ρ * (N * N) := (Nat.mul_assoc _ _ _).symm
  have e7 : (2 * D + 1) * (ρ * ρ * (N * N)) = 2 * (D * (ρ * ρ * (N * N))) + ρ * ρ * (N * N) := by grind
  have e8 : 12 * D * X = 12 * (D * X) := Nat.mul_assoc _ _ _
  rw [e1, e2] at b4
  rw [e3, e4] at b3
  rw [e5, e6] at b5
  rw [e7, e8]
  omega
end
end BookCrossing.Beyond
