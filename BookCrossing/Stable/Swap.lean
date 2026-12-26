import BookCrossing.Stable.Types
/-!
# Pairs in the wrong order

The terms that belong to a pair `q, p` in the wrong order have a positive sum.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {n m : Nat} (J : Fin n → Nat) (I : Fin m → Nat) (f : Fin n → Fin m → Nat) (Iv : Fin n → Fin m → Bool)
theorem sum_and (P : Fin n → Bool) (Q : Fin m → Bool) : (su fun w => su fun t => bi (P w && Q t)) = (su fun w => bi (P w)) * su fun t => bi (Q t) := by
  rw [← su_mul]; exact su_congr fun w => su_congr fun t => bi_and _ _
theorem sum_fst (F : Fin n → Int) : (su fun w => su fun _ : Fin m => F w) = m * su F := by
  rw [su_congr fun w => su_const (F w), su_smul', Int.mul_comm]
theorem sum_snd (F : Fin m → Int) : (su fun _ : Fin n => su fun t => F t) = n * su F := by
  rw [su_const, Int.mul_comm]

theorem sum_psV (q : Fin n) (p : Fin m) :
    (su fun w => su fun t => psV (J q) (J w) (I p) (I t) (f w p) (f q t)) =
      gs J (J q) * gs I (I p) - (su fun w => bi (Nat.beq (J w) (J q) && Nat.beq (f w p) 0)) * gs I (I p) - gs J (J q) * (su fun t => bi (Nat.beq (I t) (I p) && Nat.beq (f q t) 0))
      + gs J (pl (J q) 1) * gs I (pl (I p) 1) + gs J (pl (J q) 2) * gs I (pl (I p) 2)
      - (su fun w => bi (Nat.beq (J w) (J q) && Nat.beq (f w p) 1)) * gs I (pl (I p) 1) - (su fun w => bi (Nat.beq (J w) (J q) && Nat.beq (f w p) 2)) * gs I (pl (I p) 2)
      - gs J (pl (J q) 1) * (su fun t => bi (Nat.beq (I t) (I p) && Nat.beq (f q t) 1)) - gs J (pl (J q) 2) * (su fun t => bi (Nat.beq (I t) (I p) && Nat.beq (f q t) 2)) := by
  unfold gs
  simp only [← sum_and, ← su_sub, ← su_add]
  rfl
theorem sum_psD (q : Fin n) (p : Fin m) :
    (su fun w => su fun t => psD (J q) (J w) (I p) (I t) (f w t) (f w p) (f q t) (Iv w t) (Iv w p) (Iv q t)) =
      2 * ((su fun w => su fun t => bi (!Nat.beq (f w t) 0)) + (su fun w => su fun t => bi (Iv w t)) + n * (su fun t => bi (!Nat.beq (I t) (I p) && !Nat.beq (f q t) 0))
        + m * (su fun w => bi (!Nat.beq (J w) (J q) && !Nat.beq (f w p) 0)) + m * (su fun w => bi (Iv w p)) + n * su fun t => bi (Iv q t)) := by
  rw [← sum_snd (n := n) fun t => bi (!Nat.beq (I t) (I p) && !Nat.beq (f q t) 0), ← sum_fst (m := m) fun w => bi (!Nat.beq (J w) (J q) && !Nat.beq (f w p) 0),
    ← sum_fst (m := m) fun w => bi (Iv w p), ← sum_snd (n := n) fun t => bi (Iv q t), ← su_add, ← su_add, ← su_add, ← su_add, ← su_add, ← su_smul]
  refine su_congr fun w => ?_
  rw [← su_add, ← su_add, ← su_add, ← su_add, ← su_add, ← su_smul]
  refine su_congr fun t => ?_
  unfold psD
  simp only [wh_bi _ 2]
  grind
theorem sum_diag (q : Fin n) (p : Fin m) : (su fun w => su fun t => bi (decide (q = w)) + bi (decide (p = t))) = (m : Int) + n := by
  rw [su_congr fun w => su_add _ _, su_add, sum_fst, sum_snd, su_eq1, su_eq1, Int.mul_one, Int.mul_one]
end

/-- the numbers for a pair in the wrong order -/
theorem swap_ineq {a b L b0 b1 b2 a0 a1 a2 G0 G1 G2 F0 F1 F2 T IT FF GG Ip Iq : Int} (ha : 100 ≤ a) (hb : 100 ≤ b) (hL : 1000 ≤ L)
    (hb0 : 999 * b ≤ 1000 * b0 ∧ 1000 * b0 ≤ 1001 * b) (hb1 : 999 * b ≤ 1000 * b1 ∧ 1000 * b1 ≤ 1001 * b) (hb2 : 999 * b ≤ 1000 * b2 ∧ 1000 * b2 ≤ 1001 * b)
    (ha0 : 999 * a ≤ 1000 * a0 ∧ 1000 * a0 ≤ 1001 * a) (ha1 : 999 * a ≤ 1000 * a1 ∧ 1000 * a1 ≤ 1001 * a) (ha2 : 999 * a ≤ 1000 * a2 ∧ 1000 * a2 ≤ 1001 * a)
    (hG : G0 + G1 + G2 = b0) (hF : F0 + F1 + F2 = a0) (G0' : 0 ≤ G0) (G1' : 0 ≤ G1) (G2' : 0 ≤ G2) (F0' : 0 ≤ F0) (F1' : 0 ≤ F1) (F2' : 0 ≤ F2)
    (h1 : L * T ≤ a * b) (h2 : L * IT ≤ 3 * (a * b)) (h3 : L * FF ≤ 2 * a) (h4 : L * GG ≤ 2 * b) (h5 : L * Ip ≤ b) (h6 : L * Iq ≤ a) :
    0 ≤ (b0 * a0 - G0 * a0 - b0 * F0 + b1 * a1 + b2 * a2 - G1 * a1 - G2 * a2 - b1 * F1 - b2 * F2) - 2 * (T + IT + 3 * b * FF + 3 * a * GG + 3 * a * Ip + 3 * b * Iq) - (3 * a + 3 * b) := by
  have p1 : 0 ≤ F0 * (1001 * b - 1000 * b0) := Int.mul_nonneg F0' (by omega)
  have p2 : 0 ≤ F1 * (1001 * b - 1000 * b1) := Int.mul_nonneg F1' (by omega)
  have p3 : 0 ≤ F2 * (1001 * b - 1000 * b2) := Int.mul_nonneg F2' (by omega)
  have p4 : 0 ≤ b * (1001 * a - 1000 * a0) := Int.mul_nonneg (by omega) (by omega)
  have p5 : 0 ≤ G1 * (1000 * a0 - 1000 * a1 + 2 * a) := Int.mul_nonneg G1' (by omega)
  have p6 : 0 ≤ G2 * (1000 * a0 - 1000 * a2 + 2 * a) := Int.mul_nonneg G2' (by omega)
  have p7 : 0 ≤ a * (2 * b - G1 - G2) := Int.mul_nonneg (by omega) (by omega)
  have p8 : 0 ≤ b1 * (1000 * a1 - 999 * a) := Int.mul_nonneg (by omega) (by omega)
  have p9 : 0 ≤ a * (1000 * b1 - 999 * b) := Int.mul_nonneg (by omega) (by omega)
  have p10 : 0 ≤ b2 * (1000 * a2 - 999 * a) := Int.mul_nonneg (by omega) (by omega)
  have p11 : 0 ≤ a * (1000 * b2 - 999 * b) := Int.mul_nonneg (by omega) (by omega)
  have p12 : 0 ≤ a * (b - 100) := Int.mul_nonneg (by omega) (by omega)
  have p13 : 0 ≤ b * (a - 100) := Int.mul_nonneg (by omega) (by omega)
  have ab0 : 0 ≤ a * b := Int.mul_nonneg (by omega) (by omega)
  -- the disturbances
  have q3 := Int.mul_le_mul_of_nonneg_left h3 (by omega : 0 ≤ 3 * b)
  have q4 := Int.mul_le_mul_of_nonneg_left h4 (by omega : 0 ≤ 3 * a)
  have q5 := Int.mul_le_mul_of_nonneg_left h5 (by omega : 0 ≤ 3 * a)
  have q6 := Int.mul_le_mul_of_nonneg_left h6 (by omega : 0 ≤ 3 * b)
  have q : L * (T + IT + 3 * b * FF + 3 * a * GG + 3 * a * Ip + 3 * b * Iq) ≤ 22 * (a * b) := by grind
  have q' : 1000 * (T + IT + 3 * b * FF + 3 * a * GG + 3 * a * Ip + 3 * b * Iq) ≤ 22 * (a * b) := by
    rcases Int.le_total 0 (T + IT + 3 * b * FF + 3 * a * GG + 3 * a * Ip + 3 * b * Iq) with g | g
    · exact Int.le_trans (Int.mul_le_mul_of_nonneg_right hL g) q
    · omega
  generalize T + IT + 3 * b * FF + 3 * a * GG + 3 * a * Ip + 3 * b * Iq = S at q' ⊢
  subst hG hF
  grind
end BookCrossing.Stable
