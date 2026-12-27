import BookCrossing.Square.Values
/-!
# The lower bound for all large `m ≤ n ≤ 7 m² / 8`

`lower_saving`: if `m = 3 a + 1`, then no drawing is better than the formula `saving` with `i ≤ 2`. For bounded `n / m` this is `lower_ratio`, and otherwise it follows from `Cor3.full`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

/-- `10 ^ 24` -/
local notation "𝓔" => (1000000000000000000000000 : Int)

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- **The lower bound** for all sizes of the groups, if `b / a` is large and `b ≤ 21 a² / 8` -/
theorem Close.lower_saving (h : Close L a b D sb sa) (hL : 𝓔 ≤ L) (ha : 150091000000000000000000000000 * 150091000000000000000000000000 ≤ a) (hab : 10000000000000000000000000000 * a ≤ b)
    (hm : m + 2 = 3 * a) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (r2 : 8 * (b : Int) ≤ 21 * (a * a)) :
    ∃ i k l : Nat, Rng m i k l ∧ tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (crossings D : Int) + 4 * saving m n i k l := by
  by_cases B : ∃ i k l : Nat, Rng m i k l ∧ tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (crossings D : Int) + 4 * saving m n i k l
  · exact B
  have b28 : b ≤ 28 * (a * a * (a * a)) := by
    have k := Nat.le_mul_of_pos_left (a * a) (Nat.mul_pos (by omega : 0 < a) (by omega : 0 < a))
    omega
  have B0 : Btr a b (crossings D) (tri a (3 * a - m) * tri b (3 * b - n)) :=
    btr_of_saving hm (by omega : n + (3 * b - n) = 3 * b) (by omega) (by omega) (by omega) r2 fun i k l hi => Int.not_le.1 fun g => B ⟨i, k, l, hi, g⟩
  obtain ⟨R, z, aR, size⟩ := h.drw hL ha (by omega) b28 hm hn hn2 B0.zero
  rcases dev_cases h.ga_lt z.hX hm with g | ⟨c, hc, t0, t1, t2⟩
  · exact (z.even (by omega) g (by omega) B0).elim
  · obtain ⟨r, s, C⟩ := z.cor hc t0 t1 t2
    exact (⟨C, C.no_swap (by omega) (by omega) (by omega) B0, by omega⟩ : Cor3 R L a b D sb sa c _ _ _ r s).full (by omega) (x := 100000) (by decide) (by omega) (by omega) (size (2 * 100000) (by omega)) (by omega) r2
end
/-- **The lower bound** for `m = 3 a + 1` and `n ≤ 7 m² / 8` -/
theorem lower_saving : ∃ N : Nat, ∀ m n : Nat, N ≤ m → m ≤ n → 8 * n ≤ 7 * (m * m) → m % 3 = 1 → ∀ D : BookDrawing m n 3,
    ∃ i k l : Nat, Rng m i k l ∧ (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ (crossings D : Int) + saving m n i k l := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Nat, Q = 10000000000000000000000000000 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Nat, M = 150091000000000000000000000000 * 150091000000000000000000000000 := ⟨_, rfl⟩
  obtain ⟨N1, h1⟩ := lower_ratio (2 * Q)
  obtain ⟨N2, h2⟩ := optimal_close 1000000000000000000000000
  refine ⟨N1 + N2 + 3 * M + 6 * Q + 100, fun m n hm hmn hn e1 D => ?_⟩
  by_cases r : n ≤ 2 * Q * m
  · obtain ⟨k, l, h⟩ := h1 m n (by omega) hmn r e1 D
    obtain ⟨k', l', k1, l1, h'⟩ := w_bounded e1 (by omega) r k l
    refine ⟨0, k', l', ⟨by decide, fun _ => ⟨by omega, by omega⟩, by omega, by omega⟩, ?_⟩
    rw [saving_zero m n k' l' (by omega)]; omega
  · obtain ⟨D', sb, sa, hD, near⟩ := h2 m n (by omega) (by omega)
    obtain ⟨a, ha⟩ : ∃ a, a = (m + 2) / 3 := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = (n + 2) / 3 := ⟨_, rfl⟩
    rw [← ha, ← hb] at near
    have r2 : 8 * b ≤ 21 * (a * a) := by
      obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
      obtain rfl : m = 3 * x + 1 := by omega
      have e1 : (3 * x + 1) * (3 * x + 1) = 9 * (x * x) + 6 * x + 1 := by grind
      have e2 : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by grind
      rw [e1] at hn
      rw [e2]; omega
    have hab : Q * a ≤ b := by
      have k1 : 2 * Q * m = 2 * (Q * m) := Nat.mul_assoc _ _ _
      have k2 := Nat.mul_le_mul_left Q (by omega : 3 * a ≤ 2 * m)
      have k3 : Q * (3 * a) = 3 * (Q * a) := Nat.mul_left_comm _ _ _
      have k4 : Q * (2 * m) = 2 * (Q * m) := Nat.mul_left_comm _ _ _
      omega
    rw [hQ] at hab
    have r2' := Int.ofNat_le.2 r2
    push_cast at r2'
    obtain ⟨i, k, l, hi, h⟩ := near.lower_saving (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) r2'
    refine ⟨i, k, l, hi, Int.le_trans (from_tri (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h) ?_⟩
    have := hD D
    omega
end BookCrossing.Stable
