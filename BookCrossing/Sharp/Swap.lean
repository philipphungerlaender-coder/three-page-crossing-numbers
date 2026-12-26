import BookCrossing.Any.Wrong
/-!
# Pairs in the wrong order cost about `a b`

As the lemma in `Any/Wrong.lean`, with a better bound.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- the numbers for a pair in the wrong order, with the exact order of magnitude -/
theorem swap_ineq2 {a b L b0 b1 b2 a0 a1 a2 G0 G1 G2 F0 F1 F2 T IT FF GG Ip Iq : Int} (ha : 100 ≤ a) (hb : 100 ≤ b) (hL : 1000 ≤ L)
    (hb0 : 999 * b ≤ 1000 * b0 ∧ 1000 * b0 ≤ 1001 * b) (hb1 : 999 * b ≤ 1000 * b1 ∧ 1000 * b1 ≤ 1001 * b) (hb2 : 999 * b ≤ 1000 * b2 ∧ 1000 * b2 ≤ 1001 * b)
    (ha0 : 999 * a ≤ 1000 * a0 ∧ 1000 * a0 ≤ 1001 * a) (ha1 : 999 * a ≤ 1000 * a1 ∧ 1000 * a1 ≤ 1001 * a) (ha2 : 999 * a ≤ 1000 * a2 ∧ 1000 * a2 ≤ 1001 * a)
    (hG : G0 + G1 + G2 = b0) (hF : F0 + F1 + F2 = a0) (G0' : 0 ≤ G0) (G1' : 0 ≤ G1) (G2' : 0 ≤ G2) (F0' : 0 ≤ F0) (F1' : 0 ≤ F1) (F2' : 0 ≤ F2)
    (h1 : L * T ≤ a * b) (h2 : L * IT ≤ 3 * (a * b)) (h3 : L * FF ≤ 2 * a) (h4 : L * GG ≤ 2 * b) (h5 : L * Ip ≤ b) (h6 : L * Iq ≤ a) :
    a * b ≤ 2 * ((b0 * a0 - G0 * a0 - b0 * F0 + b1 * a1 + b2 * a2 - G1 * a1 - G2 * a2 - b1 * F1 - b2 * F2) - 2 * (T + IT + 3 * b * FF + 3 * a * GG + 3 * a * Ip + 3 * b * Iq) - (3 * a + 3 * b)) := by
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

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- **The terms of a pair in the wrong order have a sum of at least `a b / 2`.** -/
theorem NearAny.swap2 (h : NearAny L a b D sb sa) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (hL : 1000 ≤ L) (ha : 100 ≤ a) (hb : 100 ≤ b) (q : Fin n) (p : Fin m) (hq : IV D sb sa q p = true) :
    (a : Int) * b ≤ 2 * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p := by
  have hF := h.swap_b hL hb hq
  have hG := h.swap_a hL ha hq
  have jq := gb_lt sb q
  have ip := h.ga_lt p
  have lt : ∀ x d, pl x d < 3 := fun x d => Nat.mod_lt _ (by decide)
  have e1 : TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p =
      (su fun w => su fun t => psV (gb sb q) (gb sb w) (ga sa p) (ga sa t) (off D sb sa w p) (off D sb sa q t)) -
      (su fun w => su fun t => psD (gb sb q) (gb sb w) (ga sa p) (ga sa t) (off D sb sa w t) (off D sb sa w p) (off D sb sa q t) (IV D sb sa w t) (IV D sb sa w p) (IV D sb sa q t)) -
      su fun w : Fin n => su fun t : Fin m => bi (decide (q = w)) + bi (decide (p = t)) := by
    unfold TV
    rw [← su_sub, ← su_sub]
    exact su_congr fun w => by rw [← su_sub, ← su_sub]
  have part : ∀ {n : Nat} (N g : Fin n → Nat) (c : Nat), (∀ w, g w < 3) → (su fun w => bi (Nat.beq (N w) c && Nat.beq (g w) 0)) + (su fun w => bi (Nat.beq (N w) c && Nat.beq (g w) 1)) + (su fun w => bi (Nat.beq (N w) c && Nat.beq (g w) 2)) = gs N c := by
    intro n N g c hg
    unfold gs
    rw [← su_add, ← su_add]
    refine su_congr fun w => ?_
    have := three_groups (hg w)
    rw [bi_and, bi_and, bi_and, ← Int.mul_add, ← Int.mul_add, this, Int.mul_one]
  rw [e1, sum_psV, sum_psD, sum_diag]
  have i1 : (L : Int) * (su fun w => su fun t => bi (IV D sb sa w t)) ≤ 3 * ((a : Int) * b) := by
    rw [← su_smul]
    refine Int.le_trans (su_le fun w => h.inv_b w) ?_
    rw [su_const]
    have := Int.mul_le_mul_of_nonneg_left (by omega : (n : Int) ≤ 3 * b) (by omega : 0 ≤ (a : Int))
    grind
  have := swap_ineq2 (a := a) (b := b) (L := L) (by omega) (by omega) (by omega) (h.sb_int hL jq) (h.sb_int hL (lt (gb sb q) 1)) (h.sb_int hL (lt (gb sb q) 2)) (h.sa_int hL ip) (h.sa_int hL (lt (ga sa p) 1)) (h.sa_int hL (lt (ga sa p) 2))
    (part (gb sb) (fun w => off D sb sa w p) (gb sb q) fun w => off_lt D sb sa w p) (part (ga sa) (fun t => off D sb sa q t) (ga sa p) fun t => off_lt D sb sa q t)
    (su_nonneg fun _ => bi_nonneg _) (su_nonneg fun _ => bi_nonneg _) (su_nonneg fun _ => bi_nonneg _) (su_nonneg fun _ => bi_nonneg _) (su_nonneg fun _ => bi_nonneg _) (su_nonneg fun _ => bi_nonneg _)
    h.total' i1 hF hG (h.inv_a p) (h.inv_b q)
  have cn : (n : Int) ≤ 3 * b := by omega
  have cm : (m : Int) ≤ 3 * a := by omega
  have z1 := Int.mul_le_mul_of_nonneg_right cn (su_nonneg fun t => bi_nonneg (!Nat.beq (ga sa t) (ga sa p) && !Nat.beq (off D sb sa q t) 0))
  have z2 := Int.mul_le_mul_of_nonneg_right cm (su_nonneg fun w => bi_nonneg (!Nat.beq (gb sb w) (gb sb q) && !Nat.beq (off D sb sa w p) 0))
  have z3 := Int.mul_le_mul_of_nonneg_right cm (su_nonneg fun w => bi_nonneg (IV D sb sa w p))
  have z4 := Int.mul_le_mul_of_nonneg_right cn (su_nonneg fun t => bi_nonneg (IV D sb sa q t))
  omega
end
end BookCrossing.Stable
