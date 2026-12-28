import BookCrossing.Order.BandDrawing
/-! # Orders of the vertices with a rotational symmetry and a reflection: the exact number of crossings -/
namespace BookCrossing.Order
open BookCrossing
variable {m n k p q : Nat}

theorem psi_neg {x y : Nat} (hq : 0 < q) (h : (x + y) % q = 0) : psi q x = psi q y := by
  have h1 := Nat.mod_lt x hq
  have h2 := Nat.mod_lt y hq
  rw [Nat.add_mod] at h
  unfold psi
  by_cases h3 : x % q + y % q < q
  · rw [Nat.mod_eq_of_lt h3] at h
    rw [show x % q = 0 by omega, show y % q = 0 by omega]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    rw [show x % q = q - y % q by omega, show ((q - y % q : Nat) : Int) = q - (y % q : Nat) by omega]; grind
theorem psi_per (x s : Nat) : psi q (x + q * s) = psi q x := by unfold psi; rw [Nat.add_mul_mod_self_left]
theorem psi_le {x : Nat} (h : x ≤ q) : psi q x = x * (q - x) := by
  unfold psi
  rcases Nat.eq_or_lt_of_le h with h1 | h1
  · subst h1; rw [Nat.mod_self]; simp
  · rw [Nat.mod_eq_of_lt h1]
theorem S_period {f : Nat → Int} (h : ∀ r, f (r + p) = f r) (s : Nat) : S p (fun r => f (s + r)) = S p f := by
  have h1 := S_shift f 0 (fun a => by rw [h]; omega) s
  rw [Int.mul_zero, Int.add_zero] at h1
  rw [← h1]; exact S_ext (fun r => by rw [Nat.add_comm]) p

/-- If the order does not change under a reflection, then the sum over all arcs can be written with sums of the numbers of b-vertices instead of differences. -/
theorem shifted_mirror {K : Circ m n} (hq : 0 < q) (h : Rot K p q) {u v w : Nat} (hv : p ≤ v) (hw : ∀ t, t < p → K.da (u + t) + K.da (v - t) = w) : shifted K p q (w * (q - 1)) = arcs K p q := by
  unfold shifted arcs
  apply S_ext; intro a
  have h1 : w + w * (q - 1) = q * w := by
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_comm q w]; omega
  have h2 : (q - 1) * K.da a + K.da a = q * K.da a := by
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.succ_mul]
  rw [S_period (f := fun r => psi q (K.da a + K.da r + w * (q - 1))) (fun r => by rw [h.da, show K.da a + (K.da r + q) + w * (q - 1) = K.da a + K.da r + w * (q - 1) + q * 1 by omega, psi_per]) a,
    ← S_period (f := fun r => psi q (K.da a + K.da r + w * (q - 1))) (fun r => by rw [h.da, show K.da a + (K.da r + q) + w * (q - 1) = K.da a + K.da r + w * (q - 1) + q * 1 by omega, psi_per]) u]
  have h3 : ∀ t, t < p → psi q (K.da a + K.da (u + t) + w * (q - 1)) = (fun s => psi q (K.da (v - (p - 1) + s) + (q - 1) * K.da a)) (p - 1 - t) := fun t ht => by
    dsimp only
    have h4 := hw t ht
    rw [show v - (p - 1) + (p - 1 - t) = v - t by omega]
    refine psi_neg hq ?_
    rw [show K.da a + K.da (u + t) + w * (q - 1) + (K.da (v - t) + (q - 1) * K.da a) = q * (w + K.da a) by rw [Nat.mul_add]; omega]
    exact Nat.mul_mod_right _ _
  rw [S_congr h3, S_rev (fun s => psi q (K.da (v - (p - 1) + s) + (q - 1) * K.da a)),
    S_period (f := fun s => psi q (K.da s + (q - 1) * K.da a)) (fun r => by rw [h.da, show K.da r + q + (q - 1) * K.da a = K.da r + (q - 1) * K.da a + q * 1 by omega, psi_per]) (v - (p - 1)),
    ← S_period (f := fun s => psi q (K.da s + (q - 1) * K.da a)) (fun r => by rw [h.da, show K.da r + q + (q - 1) * K.da a = K.da r + (q - 1) * K.da a + q * 1 by omega, psi_per]) a]
  apply S_congr; intro r hr
  have h5 := h.arc_le a (Nat.le_of_lt hr)
  rw [show K.da (a + r) + (q - 1) * K.da a = K.da (a + r) - K.da a + q * K.da a by omega, psi_per, psi_le (by omega), show ((K.da (a + r) - K.da a : Nat) : Int) = ((K.da (a + r) : Nat) : Int) - K.da a by omega]

theorem mirrored_da {D : BookDrawing m n k} (h : Mirrored D) {K : Circ m n} {x y : Nat → Nat} (hS : Sorted D K x y) : ∃ u v w, m ≤ v ∧ ∀ t, t < m → K.da (u + t) + K.da (v - t) = w := by
  obtain ⟨i₀, j₀, h⟩ := h
  obtain ⟨u, hu, eu⟩ := hS.surjA i₀.isLt
  obtain ⟨v, hv, ev⟩ := hS.surjA j₀.isLt
  have eu' : (⟨x u, hS.ha u hu⟩ : Fin m) = i₀ := Fin.ext eu
  have ev' : (⟨x v, hS.ha v hv⟩ : Fin m) = j₀ := Fin.ext ev
  refine ⟨u, v + m, K.da u + K.da (v + m), by omega, fun t ht => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = if u + t < m then u + t else u + t - m := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = if t ≤ v then v - t else v + m - t := ⟨_, rfl⟩
  have la : a < m := by rw [ha]; split <;> omega
  have lb : b < m := by rw [hb]; split <;> omega
  have h1 := h ⟨x a, hS.ha a la⟩ ⟨x b, hS.ha b lb⟩
  rw [← eu', ← ev', arc_a hS hu la, arc_a hS lb hv, arc_b hS hu la, arc_b hS lb hv] at h1
  have h2 := h1 (by unfold cyc; rw [ha, hb]; split <;> split <;> split <;> split <;> omega)
  have h3 : gap K u a = K.da (u + t) - K.da u := by
    unfold gap
    by_cases h4 : u + t < m
    · rw [ite_eq_left h4] at ha; rw [ha, ite_eq_left (by omega)]
    · rw [ite_eq_right h4] at ha
      have h5 := K.da_per a
      rw [show a + m = u + t by omega] at h5
      by_cases h6 : u ≤ a
      · omega
      · rw [ite_eq_right h6, h5]
  have h4 : gap K b v = K.da (v + m) - K.da (v + m - t) := by
    unfold gap
    have h7 := K.da_per v
    by_cases h4 : t ≤ v
    · rw [ite_eq_left h4] at hb
      have h5 := K.da_per b
      rw [show b + m = v + m - t by omega] at h5
      rw [ite_eq_left (by omega), h7, h5]; omega
    · rw [ite_eq_right h4] at hb; rw [ite_eq_right (by omega), h7, hb]
  have h5 := K.da_mono (show u ≤ u + t by omega)
  have h6 := K.da_mono (show v + m - t ≤ v + m by omega)
  omega
end BookCrossing.Order
