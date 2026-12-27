import BookCrossing.Optimal.Vertex
/-! # The estimate for one vertex, if the vertices in the wrong order are on its right side -/
namespace BookCrossing.Stable.Star
open BookCrossing
namespace Line

theorem le_of_scaled {T x a : Int} {n : Int} (hT : n ≤ T) (hn : 0 < n) (h : T * x ≤ a) (ha : 0 ≤ a) : n * x ≤ a := by
  rcases Int.le_total 0 x with hx | hx
  · have := Int.mul_nonneg (show 0 ≤ T - n by omega) hx; grind
  · have := Int.mul_nonneg (Int.le_of_lt hn) (show 0 ≤ -x by omega); grind

section
variable {M N a b : Nat} (X : Line M N)
/-- the drawing is close to the normal drawing on the whole, with relative error `1 / T` -/
structure Glob (a b : Nat) (X : Line M N) (T : Int) : Prop where
  sM : ∀ i, i < 3 → T * X.gM i ≤ T * a + a ∧ T * a ≤ T * X.gM i + a
  sN : ∀ j, j < 3 → T * X.gN j ≤ T * b + b ∧ T * b ≤ T * X.gN j + b
  off : T * (Su fun w => Su fun t => ic (X.off w t)) ≤ a * b
  iv : T * (Su fun w => Su fun s => ic (X.ivR w s ∨ X.ivL w s)) ≤ a * b
/-- what we want to know about the vertex `q` -/
def Fine (a b : Nat) (X : Line M N) (K : Int) (q : Fin N) : Prop :=
  K * (Su fun s => ic (X.ivR q s ∨ X.ivL q s)) ≤ a ∧ K * (Su fun s => ic (X.nb q s = 1 ∧ X.off q s)) ≤ a ∧
  ((b : Int) ≤ 8 * (Su fun w => ic (X.left q w)) → K * (Su fun s => ic (X.nb q s = 0 ∧ X.off q s)) ≤ a) ∧
  ((b : Int) ≤ 8 * (Su fun w => ic (X.left w q)) → K * (Su fun s => ic (X.nb q s = 2 ∧ X.off q s)) ≤ a)

theorem fine_R (hm : M ≤ 3 * a) (hm2 : 3 * a ≤ M + 2) {K : Int} (hK : 1 ≤ K) (ha : 2000000 * (K * K) ≤ a) (hb : 2000000 * (K * K) ≤ b)
    (hX : X.Glob a b (2000000 * (K * K))) (q : Fin N) (hq : ∀ s, ¬ X.ivL q s) (h10 : 10 * (Su fun s => ic (X.ivR q s ∨ X.ivL q s)) ≤ 9 * a)
    (hc : 2 * X.cr q ≤ 3 * ((a : Int) * a * b) + 40 * ((a : Int) * a)) : X.Fine a b K q := by
  have hKK : 1 ≤ K * K := by have := Int.mul_nonneg (show 0 ≤ K - 1 by omega) (show 0 ≤ K + 1 by omega); grind
  have hM : M ≠ 0 := by omega
  have e3 := X.A3_eq q hq
  have eA := X.A03_eq q hq; have eA1 := X.A1_eq q hq; have eA2 := X.A2_eq q hq; have eAs := X.A_sum q hq
  have eB := X.B03_eq q hq hM; have eB1 := X.B1_eq q hq hM; have eB2 := X.B2_eq q hq hM
  have eB0 := X.B0_ge q hq hM; have eB3 := X.B3_ge q hq hM
  have w1 := X.wrong1 q hq; have w0 := X.wrong0 q hq; have w2 := X.wrong2 q hq
  have n1 := X.n1_le q hq; have n2 := X.n2_le q hq
  have hcost := X.cost_eq q hq
  unfold Fine
  rw [w1, w2, ← e3]
  rw [← e3] at h10
  rw [← hcost] at hc
  clear e3 hcost w1 w2
  generalize X.data q hq = Y at *
  have g0 := hX.sM _ (Nat.mod_lt (0 + (X.σ q + 1) / 2) (by omega : 3 > 0))
  have g1 := hX.sM _ (Nat.mod_lt (1 + (X.σ q + 1) / 2) (by omega : 3 > 0))
  have g2 := hX.sM _ (Nat.mod_lt (2 + (X.σ q + 1) / 2) (by omega : 3 > 0))
  have k0 := hX.sN _ (Nat.mod_lt (X.σ q / 2) (by omega : 3 > 0))
  have k1 := hX.sN _ (Nat.mod_lt (X.σ q / 2 + 1) (by omega : 3 > 0))
  have k2 := hX.sN _ (Nat.mod_lt (X.σ q / 2 + 2) (by omega : 3 > 0))
  rw [← eA] at g0; rw [← eA1] at g1; rw [← eA2] at g2; rw [← eB] at k0; rw [← eB1] at k1; rw [← eB2] at k2
  clear eA eA1 eA2 eB eB1 eB2
  have t1 : 2000000 * (K * K) * Y.n1 ≤ a * b := Int.le_trans (Int.mul_le_mul_of_nonneg_left n1 (by omega)) hX.off
  have t2 : 2000000 * (K * K) * Y.n2 ≤ a * b := Int.le_trans (Int.mul_le_mul_of_nonneg_left n2 (by omega)) hX.iv
  clear n1 n2
  have a0 : (0 : Int) < a := by omega
  have b0 : (0 : Int) < b := by omega
  -- sizes
  have T1 : 1 ≤ 2000000 * (K * K) := by omega
  have T20 : 20 ≤ 2000000 * (K * K) := by omega
  generalize hT : 2000000 * (K * K) = T at *
  have Tp : 0 < T := by omega
  have c0 := le_of_scaled T1 (by omega) (show T * (Y.A 0 + Y.A 3 - a) ≤ a by grind) (by omega)
  have c1 := le_of_scaled T1 (by omega) (show T * (Y.A 1 - a) ≤ a by grind) (by omega)
  have c2 := le_of_scaled T1 (by omega) (show T * (Y.A 2 - a) ≤ a by grind) (by omega)
  have c0' := le_of_scaled T20 (by omega) (show T * (a - (Y.A 0 + Y.A 3)) ≤ a by grind) (by omega)
  have d0 := le_of_scaled T1 (by omega) (show T * (Y.B 0 + Y.B 3 + 1 - b) ≤ b by grind) (by omega)
  have d0' := le_of_scaled T20 (by omega) (show T * (b - (Y.B 0 + Y.B 3 + 1)) ≤ b by grind) (by omega)
  have hA0 := Y.A_nonneg 0; have hA1 := Y.A_nonneg 1; have hA2 := Y.A_nonneg 2; have hA3 := Y.A_nonneg 3
  have hB0 := Y.B_nonneg 0; have hB3 := Y.B_nonneg 3
  have S : Y.Sizes (2 * b / T) (2 * a / T) (2 * a) (2 * b) := by
    have div : ∀ x y : Int, T * x ≤ y → x ≤ y / T := fun x y h => (Int.le_ediv_iff_mul_le Tp).2 (by rw [Int.mul_comm]; exact h)
    refine ⟨Int.ediv_nonneg (by omega) (by omega), Int.ediv_nonneg (by omega) (by omega), ?_, ?_, ?_, ?_, ?_, ?_, by omega, by omega, by omega, by omega, by omega⟩
    · have := div (Y.B 0 + Y.B 3 - Y.B 1) (2 * b) (by grind); omega
    · have := div (Y.B 0 + Y.B 3 - Y.B 2) (2 * b) (by grind); omega
    · have := div (Y.A 0 + Y.A 3 - Y.A 1) (2 * a) (by grind); omega
    · have := div (Y.A 1 - (Y.A 0 + Y.A 3)) (2 * a) (by grind); omega
    · have := div (Y.A 0 + Y.A 3 - Y.A 2) (2 * a) (by grind); omega
    · have := div (Y.A 2 - (Y.A 0 + Y.A 3)) (2 * a) (by grind); omega
  have hm := Y.master S
  have hM3 : (M : Int) ≤ 3 * a := by omega
  have n10 : 0 ≤ Y.n1 := Su_nonneg fun w => Su_nonneg fun t => ic_nonneg _
  have n20 : 0 ≤ Y.n2 := Su_nonneg fun w => Su_nonneg fun t => ic_nonneg _
  have t3 := Int.mul_le_mul_of_nonneg_left hM3 n10
  have t4 := Int.mul_le_mul_of_nonneg_left hM3 n20
  have t5 := Int.mul_le_mul_of_nonneg_left hM3 (Int.add_nonneg (Int.mul_nonneg S.he (by omega : 0 ≤ 2 * (a : Int))) (Int.mul_nonneg S.he' (by omega : 0 ≤ 2 * (b : Int))))
  have hm := Int.le_trans hm (show _ ≤ 2 * (Y.cost + (Y.n1 * (3 * a) + Y.n2 * (3 * a))) + 4 * (2 * b / T * (2 * a) + 2 * a / T * (2 * b)) * (3 * a) by grind)
  have P := pen_bound (d := 3 * a - M) (a := a) (b := b) (L := T) (c := Y.cost) (by omega) ha hb hB0 hB3 hA0 hA3 (by omega) (by omega) (by omega) (by grind) (by omega) (by grind) (by omega) hc t1 t2
    (Int.mul_ediv_self_le (by omega)) (Int.mul_ediv_self_le (by omega)) hm
  have y1 : Y.y0 ≤ Y.A 1 := Su_mono fun s => ic_mono fun h => h.1
  have y2 : Y.y2 ≤ Y.A 1 := Su_mono fun s => ic_mono fun h => h.1
  have z1 := Y.z2_nonneg
  rw [← hT] at P
  have aab : 0 ≤ (a : Int) * a * b := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have P : 1000000 * (K * K) * pen (Y.B 0) (Y.B 3) (Y.A 0) (Y.A 3) Y.x0 Y.y0 Y.y2 Y.z2 ≤ 162 * ((a : Int) * a * b) := by
    generalize pen (Y.B 0) (Y.B 3) (Y.A 0) (Y.A 3) Y.x0 Y.y0 Y.y2 Y.z2 = p at P ⊢
    have e : 2000000 * (K * K) * p = 2 * (1000000 * (K * K) * p) := by grind
    omega
  obtain ⟨r1, r2, r3, r4⟩ := consequences (a := a) (b := b) (K := K) hK a0 b0 hB0 hB3 (by omega) hA3 Y.x0_nonneg Y.y0_nonneg Y.y2_nonneg (by omega) (by omega) (by omega) P
  have r0 := Int.mul_nonneg (show 0 ≤ K by omega) hA3
  refine ⟨by omega, r2, fun h => ?_, fun h => r4 (by omega)⟩
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left w0 (by omega)) (r3 (by omega))
end
end Line
end BookCrossing.Stable.Star
