import BookCrossing.Sharp.All
import BookCrossing.Sharp.Wide
import BookCrossing.Sharp.Two2
/-!
# The final form of the theorem: a condition on `n / m` is only needed if `m` leaves the remainder 1 modulo 3
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {m n a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- **The remainders (0, 1) and (2, 1)** for all `b ≥ a`. -/
theorem NearAny.low_two_w (h : NearAny 1000000 a b D sb sa) (hab : a ≤ b) (ha : 1000000000000000000000 ≤ a) (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 1) (hn : n + 2 = 3 * b)
    {g : Int} (hg : 0 ≤ g) (g0 : 2 * (a : Int) - 2 * b + 1 ≤ g) (g1 : 3 * a = m + 1 → 2 * (a : Int) - 3 ≤ g) :
    tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D + 4 * g := by
  by_cases hc : 4 * (crossings D : Int) ≤ tri a (3 * a - m) * tri b (3 * b - n)
  · obtain ⟨hX, hY, hM, hI⟩ := h.coarse_w (by omega) hm hm2 (by omega) (by omega) hab (by omega) (by omega) hc fun q p r => h.swap2 hm (by omega) (by omega) (by omega) (by omega) q p r
    have eL := h.GL_ge_w (s := 4 * (a : Int) / 1000000 + 1) (s' := 4 * (b : Int) / 1000000 + 1) (G := 2 * a - 2 * (4 * (a : Int) / 1000000 + 1) - 8) (by omega) (by omega) (by omega) (by omega) (by omega) hX hY
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have eR := h.GR_ge_w (s := 4 * (a : Int) / 1000000 + 1) (s' := 4 * (b : Int) / 1000000 + 1) (G := 2 * a - 2 * (4 * (a : Int) / 1000000 + 1) - 8) (by omega) (by omega) (by omega) (by omega) (by omega) hX hY
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact h.two_core hm hm2 hn (by omega) (by omega) (by omega) hX hY hM hI eL eR (by omega) (by rw [KC_val]; omega) (by rw [KC_val]; omega) (fun _ => by rw [KC_val]; omega) (by rw [KC_val]; omega) hg g0 g1
  · omega

/-- **The remainders (0, 1)** for `b ≤ a ≤ (3 - 1 / K) b`. -/
theorem NearAny.low_zero_one {L K : Nat} (h : NearAny L a b D sb sa) (hK : 1 ≤ K) (hL : 1000000 * K ≤ L) (hba : b ≤ a) (r : K * a + b ≤ 3 * (K * b)) (hb : 2 * (K * (384000112000000000008 + 108)) ≤ b)
    (hm : m = 3 * a) (hn : n + 2 = 3 * b) {g : Int} (hg : 0 ≤ g) (g0 : 2 * (a : Int) - 2 * b + 1 ≤ g) :
    tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D + 4 * g := by
  have k0 : (384000112000000000008 + 108) ≤ K * (384000112000000000008 + 108) := Nat.le_mul_of_pos_left _ hK
  have ab : a ≤ 3 * b := Nat.le_of_mul_le_mul_left (by rw [Nat.mul_left_comm]; omega : K * a ≤ K * (3 * b)) hK
  by_cases hc : 4 * (crossings D : Int) ≤ tri a (3 * a - m) * tri b (3 * b - n)
  · obtain ⟨hX, hY, hM, hI⟩ := h.coarse (by omega) (by omega) (by omega) (by omega) (by omega) ab (by omega) (by omega) (by omega) hc fun q p r => h.swap2 (by omega) (by omega) (by omega) (by omega) (by omega) q p r
    have L0 : 0 < (L : Int) := by omega
    obtain ⟨t, ht⟩ : ∃ t : Int, t = 4 * ((a : Int) + b) / L := ⟨_, rfl⟩
    have t1 : (L : Int) * t + 4 * ((a : Int) + b) % L = 4 * ((a : Int) + b) := by rw [ht]; exact Int.mul_ediv_add_emod _ _
    have t2 := Int.emod_nonneg (4 * ((a : Int) + b)) (by omega : (L : Int) ≠ 0)
    have t3 := Int.emod_lt_of_pos (4 * ((a : Int) + b)) L0
    have t0 : 0 ≤ t := by rw [ht]; exact Int.ediv_nonneg (by omega) (by omega)
    have t4 : 1000000 * ((K : Int) * t) ≤ L * t := by
      have := Int.mul_le_mul_of_nonneg_right (by omega : 1000000 * (K : Int) ≤ L) t0
      grind
    have t5 : (t + 1) * (L : Int) = L * t + L := by grind
    have K1 : (1 : Int) ≤ K := by omega
    have t6 : t ≤ (K : Int) * t := by
      have := Int.mul_le_mul_of_nonneg_right K1 t0
      omega
    have r1 : (K : Int) * a + b ≤ 3 * (K * b) := by exact_mod_cast r
    have r2 : 2 * ((K : Int) * (384000112000000000008 + 108)) ≤ b := by omega
    have q : (384000112000000000008 : Int) + 8 * t + 108 ≤ 3 * b - a := by
      refine Int.le_of_mul_le_mul_left (a := K) ?_ (by omega)
      have e1 : (K : Int) * (384000112000000000008 + 8 * t + 108) = K * (384000112000000000008 + 108) + 8 * (K * t) := by grind
      have e2 : (K : Int) * (3 * b - a) = 3 * (K * b) - K * a := by grind
      rw [e1, e2]; omega
    have eL := h.GL_ge_w (s := t + 1) (s' := t + 1) (G := 2 * b - 2 * (t + 1) - 8) (by omega) (by omega) (by omega) (by omega) (by omega) hX hY
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have eR := h.GR_ge_w (s := t + 1) (s' := t + 1) (G := 2 * b - 2 * (t + 1) - 8) (by omega) (by omega) (by omega) (by omega) (by omega) hX hY
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact h.two_core (by omega) (by omega) hn (by omega) (by omega) (by omega) hX hY hM hI eL eR (by omega) (by rw [KC_val]; omega) (by rw [KC_val]; omega) (fun _ => by omega) (by rw [KC_val]; omega) hg g0 (fun _ => by omega)
  · omega
end

/-- the lower bound for `m % 3 = 2` and `n % 3 = 1`, for all `n ≥ m` -/
theorem lower_two_one : ∃ N : Nat, ∀ m n : Nat, N ≤ m → m ≤ n → m % 3 = 2 → n % 3 = 1 → ∀ D : BookDrawing m n 3,
    (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ crossings D + (2 * (m / 3) - 1) := by
  obtain ⟨N, h⟩ := optimal_near 1000000
  refine ⟨N + 3000000000000000000000, fun m n hm hmn h3 h4 D => ?_⟩
  obtain ⟨D', sb, sa, hD, hN⟩ := h m n (by omega) (by omega)
  have k := hN.low_two_w (by omega) (by omega) (by omega) (by omega) (by omega) (g := (2 * (m / 3) - 1 : Nat)) (by omega) (by omega) (by omega)
  exact Nat.le_trans (from_tri (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) k) (Nat.add_le_add_right (hD D) _)

/-- the lower bound for `m % 3 = 1` and `n % 3 = 0`, for `n ≤ (3 - 1 / K) m` -/
theorem lower_one_zero (K : Nat) : ∃ N : Nat, ∀ m n : Nat, N ≤ m → m ≤ n → K * n + m ≤ 3 * (K * m) → m % 3 = 1 → n % 3 = 0 → ∀ D : BookDrawing m n 3,
    (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ crossings D + (2 * (n / 3 - m / 3) - 1) := by
  obtain ⟨N, h⟩ := optimal_near (1000000 * K)
  refine ⟨N + 6 * (K * (384000112000000000008 + 108)) + 10, fun m n hm hmn r h3 h4 D => ?_⟩
  have K1 : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with z | z
    · subst z; omega
    · exact z
  obtain ⟨D', sb, sa, hD, hN⟩ := h n m (by omega) (by omega)
  have r' : K * ((n + 2) / 3) + (m + 2) / 3 ≤ 3 * (K * ((m + 2) / 3)) := by
    have e1 : K * n = 3 * (K * ((n + 2) / 3)) := by rw [Nat.mul_left_comm]; exact congrArg (K * ·) (by omega)
    have e2 : K * m + K * 2 = 3 * (K * ((m + 2) / 3)) := by rw [Nat.mul_left_comm, ← Nat.mul_add]; exact congrArg (K * ·) (by omega)
    omega
  have k := hN.low_zero_one K1 (Nat.le_refl _) (by omega) r' (by omega) (by omega) (by omega) (g := (2 * (n / 3 - m / 3) - 1 : Nat)) (by omega) (by omega)
  have k2 := from_tri (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) k
  have k3 := hD (other D)
  rw [crossings_other] at k3
  rw [Nat.mul_comm]
  exact Nat.le_trans k2 (Nat.add_le_add_right k3 _)

/-- **The exact values.** For every `K` there is an `N` such that the 3-page crossing number of `K_{m,n}` is `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋ - gain m n` for all `m` and `n` with `N ≤ m ≤ n`,
where we need `n ≤ (3 - 1 / K) m` if `m` leaves the remainder 1 modulo 3 and `n` is divisible by 3, and `n ≤ (2 - 1 / K) m` if `m` leaves the remainder 1 and `n` is not divisible by 3. -/
theorem exact_values_best (K : Nat) : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → m ≤ n → (m % 3 = 1 → K * n + m ≤ (if n % 3 = 0 then 3 else 2) * (K * m)) → IsBookCrossingNumber m n 3 c →
    c + gain m n = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨N0, h0⟩ := lower_bound_full
  obtain ⟨N1, h1⟩ := exact_values K
  obtain ⟨N2, h2⟩ := lower_two_one
  obtain ⟨N3, h3⟩ := lower_one_zero K
  refine ⟨N0 + N1 + N2 + N3 + 4, fun m n c hm hmn r hc => ?_⟩
  by_cases e1 : m % 3 = 1
  · have r := r e1
    by_cases e0 : n % 3 = 0
    · rw [ite_eq_left e0] at r
      refine Nat.le_antisymm (upper_exact (by omega) hmn hc) ?_
      obtain ⟨⟨D, hD⟩, _⟩ := hc
      have g : gain m n = 2 * (n / 3 - m / 3) - 1 := by unfold gain; rw [ite_eq_left e1, ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [← hD, g]
      exact h3 m n (by omega) hmn r e1 e0 D
    · rw [ite_eq_right e0] at r
      exact h1 m n c (by omega) hmn r hc
  · refine Nat.le_antisymm (upper_exact (by omega) hmn hc) ?_
    obtain ⟨⟨D, hD⟩, _⟩ := hc
    rw [← hD]
    by_cases e2 : m % 3 = 2 ∧ n % 3 = 1
    · have g : gain m n = 2 * (m / 3) - 1 := by unfold gain; rw [ite_eq_right e1, ite_eq_left e2]
      rw [g]; exact h2 m n (by omega) hmn e2.1 e2.2 D
    · exact Nat.le_trans (h0 m n (by omega) (by omega) e1 (by omega) D) (Nat.le_add_right _ _)
end BookCrossing.Stable
