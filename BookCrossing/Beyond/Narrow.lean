import BookCrossing.Beyond.Wide
/-! **Case 1:** the scale of the order is at most a constant times the number of edges at a vertex on one page. Then there are many close vertices of different kinds. -/
namespace BookCrossing.Beyond
open BookCrossing.Every BookCrossing.Order

section
variable {β : Nat → Nat} {cl : Nat → Nat → Nat} {k N : Nat} (hK : Config β cl k N)
include hK
/-- the lower bound for all pages together, with the close vertices of different kinds -/
theorem narrow_sum {P S ρ t : Nat} (hρ : ρ = 8 * t) (ht : 0 < t) (hN : N = k * ρ) (hS : P * S = 2 * N) :
    6 * (ρ * ρ * sumN k fun c => N2 (2 * N) (kept cl N S P c)) + 3 * (t * t * (k * sumN t fun i => dist β (2 * N) (i + 1))) ≤
      24 * TG cl k (2 * N) + 4 * (N * N * ((ρ + 1) * (2 * ρ + 1))) + 3 * (t * t * sumN k fun c => N2 (2 * N) (switch (2 * N) S ρ t (main (2 * N) S P (page cl N c)) (kept cl N S P c))) + 3 * (k * P * (t * t * (t * t))) := by
  have h1 := sumN_le (n := k) fun c hc => local_gain (kept_clean hK S P c) hK.le (fun x y h => page_kinds hK hc (by have h1 := clean_le (L := 2 * N) (S := S) (P := P) (G := page cl N c) x y; have := (page_page hK c).le x y; unfold kept at h; omega)) ht
  rw [← hρ, sumN_add, sumN_add, sumN_add, sumN_const, sumN_const, sumN_mul, sumN_mul, sumN_mul] at h1
  have h2 := close_count β S P t
  rw [hS] at h2
  have h3 := gam_pages (k := k) (N := N) (ρ := ρ) hN
  have h4 : (sumN k fun c => X (kept cl N S P c) (2 * N)) ≤ TG cl k (2 * N) := Nat.le_trans (sumN_le fun c _ => kept_X S P c) (Nat.le_of_eq pages_crossings)
  generalize (sumN k fun c => X (kept cl N S P c) (2 * N)) = X' at *
  generalize (sumN k fun c => N2 (2 * N) (kept cl N S P c)) = E at *
  generalize (sumN k fun c => N2 (2 * N) (switch (2 * N) S ρ t (main (2 * N) S P (page cl N c)) (kept cl N S P c))) = W at *
  generalize N2 (2 * N) (closeP S t β) = C at *
  generalize (sumN t fun i => dist β (2 * N) (i + 1)) = A at *
  have h5 := Nat.mul_le_mul_left (t * t * k) h2
  have e1 : k * (4 * (2 * N * gam ρ ρ)) * 3 = 2 * (k * (2 * N * (6 * gam ρ ρ))) := by grind
  have e2 : t * t * k * (C + P * t * t) = k * (t * t * C) + k * P * (t * t * (t * t)) := by grind
  have e3 : t * t * k * A = t * t * (k * A) := Nat.mul_assoc _ _ _
  have e4 : 2 * (2 * (N * N) * ((ρ + 1) * (2 * ρ + 1))) = 4 * (N * N * ((ρ + 1) * (2 * ρ + 1))) := by grind
  have e5 : 2 * (ρ * ρ) * E = 2 * (ρ * ρ * E) := Nat.mul_assoc _ _ _
  rw [h3, e4] at e1
  rw [e2, e3] at h5
  rw [e5] at h1
  omega
/-- **Case 1.** -/
theorem narrow {D Λ P S ρ h s w : Nat} (hD : D = 167776256) (hP : 0 < P) (hρ : ρ = 16 * h) (hN : N = k * ρ) (hS : P * S = 2 * N) (h1 : N ≤ 2 * dist β (2 * N) (s + 1)) (h2 : s + 1 ≤ 2560 * ρ)
    (h3 : 30 * D ≤ Λ) (h4 : 80 * D ≤ ρ) (h5 : P * D ≤ k) (hw : w = D * (P * P * P)) (h6 : w * w ≤ k)
    (he : Λ * (2 * (N * N)) ≤ Λ * (sumN k fun c => N2 (2 * N) (kept cl N S P c)) + N * N) (hcr : TG cl k (2 * N) ≤ ρ * ρ * (N * N)) : (2 * D + 1) * (ρ * ρ * (N * N)) ≤ 12 * D * TG cl k (2 * N) := by
  have hh : 0 < h := by omega
  have b1 := narrow_sum hK (ρ := ρ) (t := 2 * h) (P := P) (S := S) (by omega) (by omega) hN hS
  have b2 := switch_sum hN hS (show 0 < ρ by omega) hcr (kept_clean hK S P) (fun c x => argmax_lt _ P hP) (kept_X S P) (2 * h) w
  -- many close vertices of different kinds
  have b3 := dist_chain hK.per h (s + 1)
  have b4 : (s + 1) / h ≤ 40960 := Nat.div_le_of_le_mul (by omega)
  have b5 : (sumN k fun c => N2 (2 * N) (kept cl N S P c)) ≤ 2 * (N * N) := by
    rw [← pages_all hK]
    exact sumN_le fun c _ => N2_le fun x y _ _ => clean_le x y
  generalize (sumN k fun c => N2 (2 * N) (kept cl N S P c)) = E at *
  generalize (sumN k fun c => N2 (2 * N) (switch (2 * N) S ρ (2 * h) (main (2 * N) S P (page cl N c)) (kept cl N S P c))) = W at *
  generalize (sumN (2 * h) fun i => dist β (2 * N) (i + 1)) = A at *
  generalize TG cl k (2 * N) = X' at *
  have c1 : N * N ≤ 2621504 * (k * A) := by
    have d1 := Nat.mul_le_mul_right A (show 2 * ((s + 1) / h + 1) ≤ 81922 by omega)
    have d2 := Nat.mul_le_mul_left h h1
    have d3 : h * (2 * dist β (2 * N) (s + 1)) = 2 * (h * dist β (2 * N) (s + 1)) := by grind
    have d4 := Nat.mul_le_mul_left (16 * k) (show h * N ≤ 163844 * A by omega)
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans d4 (Nat.le_of_eq (by grind)))
    rw [show N * N = k * ρ * N by rw [← hN], hρ]; grind
  -- the errors
  obtain ⟨d, hd⟩ : ∃ d, 2 * (N * N) = E + d := ⟨2 * (N * N) - E, by omega⟩
  have c2 : 30 * (D * d) ≤ N * N := by
    rw [hd, Nat.mul_add] at he
    have := Nat.mul_le_mul_right d h3
    rw [Nat.mul_assoc] at this
    omega
  have c3 : 32 * (D * W) ≤ 41 * (N * N) := by
    have hP3 : 0 < P * P * P := Nat.mul_pos (Nat.mul_pos hP hP) hP
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0 < 2 * (2 * h) by omega) hP3)
    have d1 := Nat.mul_le_mul_left (18 * (N * h)) h6
    have d2 : 18 * (N * h) * k * 8 = 9 * (N * N) := by rw [show N * N = k * ρ * N by rw [← hN], hρ]; grind
    have d3 : N * w * (w * ρ + 2 * h) ≤ 18 * (N * h) * (w * w) := by
      have : N * h * w ≤ N * h * w * w := by
        rcases Nat.eq_zero_or_pos w with h0 | h0
        · rw [h0]; exact Nat.zero_le _
        · exact Nat.le_mul_of_pos_right _ h0
      have e : N * w * (w * ρ + 2 * h) = 16 * (N * h * w * w) + 2 * (N * h * w) := by rw [hρ]; grind
      have e' : 18 * (N * h) * (w * w) = 18 * (N * h * w * w) := by grind
      omega
    have d4 : 8 * (4 * (N * N) + N * w * (w * ρ + 2 * h)) ≤ 41 * (N * N) := by omega
    have d5 := Nat.mul_le_mul_left (8 : Nat) b2
    have d6 := Nat.mul_le_mul_left (2 * (2 * h) * (P * P * P)) d4
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans d5 (Nat.le_trans (Nat.le_of_eq (by grind)) d6))
    rw [hw, hρ]; grind
  -- we compare all terms with `ρ * ρ * (N * N)`
  have g1 := Nat.mul_le_mul_left D b1
  have g2 := Nat.mul_le_mul_left (ρ * ρ) c2
  have g3 := Nat.mul_le_mul_left (256 * (h * h)) c1
  have g4 := Nat.mul_le_mul_right (ρ * (N * N)) h4
  have g5 := Nat.mul_le_mul_left (h * h) c3
  have g6 := Nat.mul_le_mul_left (k * (h * h * (h * h))) h5
  have g7 : D * (N * N) ≤ D * (ρ * (N * N)) := by
    have := Nat.mul_le_mul_right (D * (N * N)) (show 1 ≤ ρ by omega)
    refine Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans this (Nat.le_of_eq (by grind)))
  have e0 : 256 * (h * h) = ρ * ρ := by rw [hρ]; grind
  have e1 : D * (6 * (ρ * ρ * E) + 3 * (2 * h * (2 * h) * (k * A))) = 6 * (D * (ρ * ρ * E)) + 12 * (D * (h * h * (k * A))) := by grind
  have e2 : D * (24 * X' + 4 * (N * N * ((ρ + 1) * (2 * ρ + 1))) + 3 * (2 * h * (2 * h) * W) + 3 * (k * P * (2 * h * (2 * h) * (2 * h * (2 * h))))) =
    24 * (D * X') + 8 * (D * (ρ * ρ * (N * N))) + 12 * (D * (ρ * (N * N))) + 4 * (D * (N * N)) + 12 * (h * h * (D * W)) + 48 * (k * (h * h * (h * h)) * (P * D)) := by grind
  have e3 : D * (ρ * ρ * E) + ρ * ρ * (D * d) = 2 * (D * (ρ * ρ * (N * N))) := by
    have : D * (ρ * ρ * (2 * (N * N))) = 2 * (D * (ρ * ρ * (N * N))) := by grind
    rw [← this, hd]; grind
  have e4 : ρ * ρ * (30 * (D * d)) = 30 * (ρ * ρ * (D * d)) := by grind
  have e5 : 256 * (h * h) * (2621504 * (k * A)) = 4 * (D * (h * h * (k * A))) := by rw [hD]; grind
  have e6 : 80 * D * (ρ * (N * N)) = 80 * (D * (ρ * (N * N))) := Nat.mul_assoc _ _ _
  have e7 : ρ * (ρ * (N * N)) = ρ * ρ * (N * N) := (Nat.mul_assoc _ _ _).symm
  have e8 : h * h * (32 * (D * W)) = 32 * (h * h * (D * W)) := by grind
  have e9 : h * h * (41 * (N * N)) * 256 = 41 * (ρ * ρ * (N * N)) := by rw [← e0]; grind
  have e10 : k * (h * h * (h * h)) * k * 65536 = ρ * ρ * (N * N) := by rw [hN, hρ]; grind
  have e11 : (2 * D + 1) * (ρ * ρ * (N * N)) = 2 * (D * (ρ * ρ * (N * N))) + ρ * ρ * (N * N) := by grind
  have e12 : 12 * D * X' = 12 * (D * X') := Nat.mul_assoc _ _ _
  rw [e1, e2] at g1
  rw [e4] at g2
  rw [e5, e0] at g3
  rw [e6, e7] at g4
  rw [e8] at g5
  rw [e11, e12]
  omega
end
end BookCrossing.Beyond
