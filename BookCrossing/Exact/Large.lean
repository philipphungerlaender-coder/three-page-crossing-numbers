import BookCrossing.Exact.Total
/-! # The numbers `a` and `b` are large enough -/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem KC_val : KC 2000000 = 384000112000000000008 := by unfold KC; decide

/-- the influence of the wrong edges to neighbouring groups -/
theorem influence {K L : Nat} (hK : 1 ≤ K) (hL : 1000000 * K ≤ L) (a : Nat) : ∃ s : Int, 1 ≤ s ∧ 4 * (a : Int) ≤ s * L ∧ 1000000 * ((K : Int) * (s - 1)) ≤ 4 * a ∧ s - 1 ≤ K * (s - 1) := by
  have L0 : 0 < (L : Int) := by omega
  obtain ⟨t, ht⟩ : ∃ t : Int, t = 4 * (a : Int) / L := ⟨_, rfl⟩
  have t1 : (L : Int) * t + 4 * (a : Int) % L = 4 * (a : Int) := by rw [ht]; exact Int.mul_ediv_add_emod _ _
  have t2 := Int.emod_nonneg (4 * (a : Int)) (by omega : (L : Int) ≠ 0)
  have t3 := Int.emod_lt_of_pos (4 * (a : Int)) L0
  have t0 : 0 ≤ t := by rw [ht]; exact Int.ediv_nonneg (by omega) (by omega)
  have t4 : 1000000 * ((K : Int) * t) ≤ L * t := by
    have := Int.mul_le_mul_of_nonneg_right (by omega : 1000000 * (K : Int) ≤ L) t0
    grind
  have t5 : (t + 1) * (L : Int) = L * t + L := by grind
  have t6 := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ K) t0
  exact ⟨t + 1, by omega, by omega, by rw [Int.add_sub_cancel]; omega, by rw [Int.add_sub_cancel]; omega⟩
/-- the ratio of the two numbers -/
theorem ratio_num {F K a b s kc : Int} (hK : 1 ≤ K) (h1 : K * a + b ≤ F * (K * b)) (h2 : 1000000 * (K * (s - 1)) ≤ 16 * b) (h3 : 2 * (K * (kc + 108)) ≤ b) (hb : 0 ≤ b) : kc + 8 * s + 100 ≤ F * b - a := by
  refine Int.le_of_mul_le_mul_left (a := K) ?_ (by omega)
  have e1 : K * (kc + 8 * s + 100) = K * (kc + 108) + 8 * (K * (s - 1)) := by grind
  have e2 : K * (F * b - a) = F * (K * b) - K * a := by grind
  rw [e1, e2]; omega

/-- All conditions for the sizes of the groups that we need for `m % 3 = n % 3 = 1`. -/
structure Sized (L a b : Nat) (s : Int) : Prop where
  a0 : 1000000000000000 ≤ a
  b0 : 1000000000000000 ≤ b
  ab : a ≤ 2 * b
  ba : b ≤ 2 * a
  s0 : 0 ≤ s
  sa : 4 * (a : Int) ≤ s * L
  sb : 4 * (b : Int) ≤ s * L
  s1 : KC 2000000 + 8 * s + 100 ≤ a
  s2 : KC 2000000 + 8 * s + 100 ≤ b
  s3 : KC 2000000 + 8 * s + 100 ≤ 2 * b - a
  s4 : KC 2000000 + 8 * s + 100 ≤ 2 * a - b
  aa : 1000 * (((a : Int) + b + 1) * 2000000 + KC 2000000) ≤ (a : Int) * a
  bb : 1000 * (((a : Int) + b + 1) * 2000000 + KC 2000000) ≤ (b : Int) * b
  cc : 1000 * (((a : Int) + b + 1) * 2000000 + KC 2000000) ≤ (a : Int) * b

theorem Sized.swap {L a b : Nat} {s : Int} (h : Sized L a b s) : Sized L b a s where
  a0 := h.b0
  b0 := h.a0
  ab := h.ba
  ba := h.ab
  s0 := h.s0
  sa := h.sb
  sb := h.sa
  s1 := h.s2
  s2 := h.s1
  s3 := h.s4
  s4 := h.s3
  aa := by have := h.bb; omega
  bb := by have := h.aa; omega
  cc := by have := h.cc; rw [Int.mul_comm (b : Int) a]; omega

theorem sized {K L a b : Nat} (hK : 1 ≤ K) (hL : 1000000 * K ≤ L) (ha : 2 * (K * (384000112000000000008 + 108)) ≤ a) (hb : 2 * (K * (384000112000000000008 + 108)) ≤ b)
    (h1 : K * b + a ≤ 2 * (K * a)) (h2 : K * a + b ≤ 2 * (K * b)) : ∃ s : Int, Sized L a b s := by
  have k0 : (384000112000000000008 + 108) ≤ K * (384000112000000000008 + 108) := Nat.le_mul_of_pos_left _ hK
  have ab : a ≤ 2 * b := Nat.le_of_mul_le_mul_left (by rw [Nat.mul_left_comm]; omega : K * a ≤ K * (2 * b)) hK
  have ba : b ≤ 2 * a := Nat.le_of_mul_le_mul_left (by rw [Nat.mul_left_comm]; omega : K * b ≤ K * (2 * a)) hK
  obtain ⟨s, s0, sab, s1, s2⟩ := influence hK hL (a + b)
  have K1 : (1 : Int) ≤ K := by omega
  have r1 := ratio_num (F := 2) (a := a) (b := b) (s := s) (kc := 384000112000000000008) K1 (by exact_mod_cast h2) (by omega) (by omega) (by omega)
  have r2 := ratio_num (F := 2) (a := b) (b := a) (s := s) (kc := 384000112000000000008) K1 (by exact_mod_cast h1) (by omega) (by omega) (by omega)
  have a1 : (768000000000000000000 : Int) ≤ a := by omega
  have b1 : (768000000000000000000 : Int) ≤ b := by omega
  have p1 := Int.mul_le_mul_of_nonneg_right a1 (by omega : 0 ≤ (a : Int))
  have p2 := Int.mul_le_mul_of_nonneg_right b1 (by omega : 0 ≤ (b : Int))
  have p3 := Int.mul_le_mul_of_nonneg_right a1 (by omega : 0 ≤ (b : Int))
  refine ⟨s, ⟨by omega, by omega, ab, ba, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> rw [KC_val] <;> omega
end BookCrossing.Stable
