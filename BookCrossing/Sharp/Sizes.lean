import BookCrossing.Sharp.Both2
import BookCrossing.Sharp.Swap
/-!
# The numbers `a` and `b` are large enough
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- All conditions for the sizes of the groups that we need. The parameter `s` measures the influence of wrong edges to neighbouring groups. -/
structure Sized (L a b : Nat) (s : Int) : Prop where
  a0 : 1000000000 ≤ a
  b0 : 1000000000 ≤ b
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

theorem KC_val : KC 2000000 = 384000112000000000008 := by unfold KC; decide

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

/-- the ratio of the two numbers -/
theorem ratio_num {K a b t kc : Int} (hK : 1 ≤ K) (hb : 0 ≤ b) (h1 : K * a + b ≤ 2 * (K * b)) (h2 : 1000000 * (K * t) ≤ 12 * b) (h3 : 2 * (K * (kc + 108)) ≤ b) : kc + 8 * t + 108 ≤ 2 * b - a := by
  refine Int.le_of_mul_le_mul_left (a := K) ?_ (by omega)
  have e1 : K * (kc + 8 * t + 108) = K * (kc + 108) + 8 * (K * t) := by grind
  have e2 : K * (2 * b - a) = 2 * (K * b) - K * a := by grind
  rw [e1, e2]; omega

theorem sized (K : Nat) (hK : 1 ≤ K) : ∃ N : Nat, ∀ L a b : Nat, 1000000 * K ≤ L → N ≤ a → N ≤ b → K * b + a ≤ 2 * (K * a) → K * a + b ≤ 2 * (K * b) → ∃ s : Int, Sized L a b s := by
  refine ⟨2 * (K * (384000112000000000008 + 108)), fun L a b hL ha hb h1 h2 => ?_⟩
  have k0 : (384000112000000000008 + 108) ≤ K * (384000112000000000008 + 108) := Nat.le_mul_of_pos_left _ hK
  have ab : a ≤ 2 * b := Nat.le_of_mul_le_mul_left (by rw [Nat.mul_left_comm]; omega : K * a ≤ K * (2 * b)) hK
  have ba : b ≤ 2 * a := Nat.le_of_mul_le_mul_left (by rw [Nat.mul_left_comm]; omega : K * b ≤ K * (2 * a)) hK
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
  have h3 : 2 * ((K : Int) * (384000112000000000008 + 108)) ≤ a := by omega
  have h4 : 2 * ((K : Int) * (384000112000000000008 + 108)) ≤ b := by omega
  have r1 := ratio_num (a := a) (b := b) (t := t) K1 (by omega) (by exact_mod_cast h2) (by omega) h4
  have r2 := ratio_num (a := b) (b := a) (t := t) K1 (by omega) (by exact_mod_cast h1) (by omega) h3
  have a1 : (768000000000000000000 : Int) ≤ a := by omega
  have b1 : (768000000000000000000 : Int) ≤ b := by omega
  have p1 := Int.mul_le_mul_of_nonneg_right a1 (by omega : 0 ≤ (a : Int))
  have p2 := Int.mul_le_mul_of_nonneg_right b1 (by omega : 0 ≤ (b : Int))
  have p3 := Int.mul_le_mul_of_nonneg_right a1 (by omega : 0 ≤ (b : Int))
  refine ⟨t + 1, ⟨by omega, by omega, ab, ba, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> rw [KC_val] <;> omega

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- what we know about a drawing with at most as many crossings as the construction -/
theorem NearAny.coarse' (h : NearAny L a b D sb sa) {s : Int} (z : Sized L a b s) (hL : 1000000 ≤ L) (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 2) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2)
    (hc : 4 * (crossings D : Int) ≤ tri a (3 * a - m) * tri b (3 * b - n)) :
    excess (ga sa) a = 0 ∧ excess (gb sb) b = 0 ∧ MM D sb sa ≤ 2000000 ∧ ∀ q p, IV D sb sa q p = false :=
  h.coarse hL hm hm2 hn hn2 (by have := z.ab; omega) (by have := z.ba; omega) z.a0 z.b0 hc
    fun q p r => h.swap2 hm hn (by omega) (by have := z.a0; omega) (by have := z.b0; omega) q p r

/-- **The remainders (0, 1) and (2, 1).** -/
theorem NearAny.low_two (h : NearAny L a b D sb sa) {s : Int} (z : Sized L a b s) (hL : 1000000 ≤ L) (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 1) (hn : n + 2 = 3 * b)
    {g : Int} (hg : 0 ≤ g) (g0 : 2 * (a : Int) - 2 * b + 1 ≤ g) (g1 : 3 * a = m + 1 → 2 * (a : Int) - 3 ≤ g) :
    tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D + 4 * g := by
  by_cases hc : 4 * (crossings D : Int) ≤ tri a (3 * a - m) * tri b (3 * b - n)
  · obtain ⟨hX, hY, hM, hI⟩ := h.coarse' z hL hm (by omega) (by omega) (by omega) hc
    have z1 := z.a0
    have z2 := z.b0
    have z3 := z.s1
    have z4 := z.s2
    rw [KC_val] at z3 z4
    exact h.two hm hm2 hn (by omega) (by omega) (by omega) hX hY hM hI z.s0 z.sa z.sb (by omega) (by omega) z.s1 z.s3 hg g0 g1
  · omega

/-- **The remainders (1, 1)**, except for the case that two vertices are missing in the same group of exactly one part. -/
theorem NearAny.low_both (h : NearAny L a b D sb sa) {s : Int} (z : Sized L a b s) (hL : 1000000 ≤ L) (hm : m + 2 = 3 * a) (hn : n + 2 = 3 * b) {g : Int} (hg : KC 2000000 ≤ g)
    (one : excess (ga sa) a = 0 → excess (gb sb) b = 0 → MM D sb sa ≤ 2000000 → (∀ q p, IV D sb sa q p = false) →
      ((∃ j, j < 3 ∧ dev (gb sb) b j = -2) ∧ (∀ i, i < 3 → -1 ≤ dev (ga sa) a i)) ∨ ((∃ i, i < 3 ∧ dev (ga sa) a i = -2) ∧ ∀ j, j < 3 → -1 ≤ dev (gb sb) b j) →
      tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D + 4 * g) :
    tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D + 4 * g := by
  have z1 := z.a0
  have z2 := z.b0
  have z3 := z.s1
  have z4 := z.s2
  rw [KC_val] at z3 z4 hg
  by_cases hc : 4 * (crossings D : Int) ≤ tri a (3 * a - m) * tri b (3 * b - n)
  · obtain ⟨hX, hY, hM, hI⟩ := h.coarse' z hL (by omega) (by omega) (by omega) (by omega) hc
    rcases dev_cases h.ga_lt hX hm with d1 | ⟨i, hi, d1, _⟩ <;> rcases dev_cases (gb_lt sb) hY hn with d2 | ⟨j, hj, d2, _⟩
    · exact h.none (by omega) (by omega) (by omega) (by omega) (by omega) hX hY hM hI z.s0 z.sa z.sb (by omega) (by omega) d1 d2 (by rw [KC_val]; exact hg)
    · exact one hX hY hM hI (Or.inl ⟨⟨j, hj, d2⟩, d1⟩)
    · exact one hX hY hM hI (Or.inr ⟨⟨i, hi, d1⟩, d2⟩)
    · have := h.both (by omega) (by omega) (by omega) (by omega) (by omega) hX hY hM hI z.s0 z.sa z.sb (by omega) (by omega) hi hj d1 d2 z.aa z.bb z.cc
      omega
  · omega
end
end BookCrossing.Stable
