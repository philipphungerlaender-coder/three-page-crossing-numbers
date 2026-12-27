import BookCrossing.Quad.Close
import BookCrossing.Quad.Terms
/-!
# Pairs in the wrong order

In a drawing close to the construction, the terms that belong to a pair `q, p` in the wrong order have a sum of at least about `a b`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-! ## The terms without disturbances -/
section
variable {n m : Nat} (J : Fin n → Nat) (I : Fin m → Nat) (f : Fin n → Fin m → Nat) (Iv : Fin n → Fin m → Bool)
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

/-! ## The wrong edges at the two vertices -/
theorem mod_cases {x y : Nat} (hx : x < 3) (hy : y < 3) (h : x ≠ y) : x = pl y 1 ∨ x = pl y 2 := by
  show x = (y + 1) % 3 ∨ x = (y + 2) % 3; omega
/-- wrong pages to two groups -/
theorem two_groups {n : Nat} (N : Fin n → Nat) (g : Fin n → Nat) {c c1 c2 : Nat} (hc : ∀ w, N w ≠ c → N w = c1 ∨ N w = c2) :
    (su fun w => bi (!Nat.beq (N w) c && !Nat.beq (g w) 0)) ≤ (su fun w => bi (Nat.beq (N w) c1 && !Nat.beq (g w) 0)) + su fun w => bi (Nat.beq (N w) c2 && !Nat.beq (g w) 0) := by
  rw [← su_add]
  refine su_le fun w => ?_
  have e1 := bi_nonneg (Nat.beq (N w) c1 && !Nat.beq (g w) 0)
  have e2 := bi_nonneg (Nat.beq (N w) c2 && !Nat.beq (g w) 0)
  by_cases h : N w = c
  · rw [h] at e1 e2 ⊢
    rw [Nat.beq_refl, Bool.not_true, Bool.false_and, bi_false (p := false) rfl]; omega
  · rw [beq_ne h, Bool.not_false, Bool.true_and]
    rcases hc w h with e | e
    · rw [e] at e2 ⊢
      rw [Nat.beq_refl, Bool.true_and]; omega
    · rw [e] at e1 ⊢
      rw [Nat.beq_refl, Bool.true_and]; omega
section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
theorem Close.swap_b (h : Close L a b D sb sa) (hL : 1000 ≤ L) (hb : 100 ≤ b) {q : Fin n} {p : Fin m} (hq : IV D sb sa q p = true) :
    (L : Int) * (su fun t => bi (!Nat.beq (ga sa t) (ga sa p) && !Nat.beq (off D sb sa q t) 0)) ≤ 2 * a := by
  have hv := (IV_iff q p).1 hq
  have o := ord_b (D := D) h.rb
  have i1 := h.inv_a p
  have i2 := small_1000 (by omega) (su_nonneg fun _ => bi_nonneg _) i1
  have size := (h.sb_int hL (gb_lt sb q)).1
  have o1 := h.opp_b q
  have jq := gb_lt sb q
  have key : ∀ X : Int, (L : Int) * X ≤ a → (su fun t => bi (!Nat.beq (ga sa t) (ga sa p) && !Nat.beq (off D sb sa q t) 0)) ≤ (su fun s => bi (Nat.beq (ga sa s) (pl (gb sb q) 1) && !Nat.beq (off D sb sa q s) 0)) + X →
      (L : Int) * (su fun t => bi (!Nat.beq (ga sa t) (ga sa p) && !Nat.beq (off D sb sa q t) 0)) ≤ 2 * a := by
    intro X h1 h2
    have h3 := Int.mul_le_mul_of_nonneg_left h2 (by omega : 0 ≤ (L : Int))
    rw [Int.mul_add] at h3; omega
  unfold inv at hv
  rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- `p` belongs on the right side of `q`
    have hp : ga sa p = gb sb q := by have := h.rb q; have := h.ra p; unfold ga gb; omega
    have r : rg (LB D sb) q ≤ su fun w => bi (IV D sb sa w p) := su_le fun w => bi_le fun r => (IV_iff w p).2 (by
      have g := (LB_iff q w).1 r
      have := h.ra p; have := h.rb q
      unfold lb at g; unfold inv; omega)
    have g := half o q (by omega) size (by omega)
    refine key _ (h.left_b q g) (two_groups _ _ fun t e => ?_)
    rw [hp] at e
    exact mod_cases (h.ga_lt t) jq e
  · have hp : ga sa p = pl (gb sb q) 2 := by
      have := h.rb q; have := h.ra p
      show sa p / 2 = (sb q / 2 % 3 + 2) % 3
      omega
    have r : lf (LB D sb) q ≤ su fun w => bi (IV D sb sa w p) := su_le fun w => bi_le fun r => (IV_iff w p).2 (by
      have g := (LB_iff w q).1 r
      have := h.ra p; have := h.rb q
      unfold lb at g; unfold inv; omega)
    have g := half o.rev q (by omega) size (Int.le_trans (Int.mul_le_mul_of_nonneg_left r (by omega)) (by omega))
    refine key _ (h.right_b q g) (two_groups _ _ fun t e => ?_)
    rw [hp] at e
    have := h.ga_lt t
    have e : ga sa t ≠ (gb sb q + 2) % 3 := e
    show ga sa t = (gb sb q + 1) % 3 ∨ ga sa t = gb sb q
    omega
theorem Close.swap_a (h : Close L a b D sb sa) (hL : 1000 ≤ L) (ha : 100 ≤ a) {q : Fin n} {p : Fin m} (hq : IV D sb sa q p = true) :
    (L : Int) * (su fun w => bi (!Nat.beq (gb sb w) (gb sb q) && !Nat.beq (off D sb sa w p) 0)) ≤ 2 * b := by
  have hv := (IV_iff q p).1 hq
  have o := ord_a (D := D) h.ra
  have i1 := h.inv_b q
  have i2 := small_1000 (by omega) (su_nonneg fun _ => bi_nonneg _) i1
  have size := (h.sa_int hL (h.ga_lt p)).1
  have ip := h.ga_lt p
  have o1 : (L : Int) * (su fun w => bi (Nat.beq (gb sb w) (pl (ga sa p) 2) && !Nat.beq (off D sb sa w p) 0)) ≤ b := by
    refine Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun w => bi_le fun r => ?_) (by omega)) (h.opp_a p)
    rw [Bool.and_eq_true, beq_iff] at r ⊢
    refine ⟨?_, r.2⟩
    have g := r.1
    have g : gb sb w = (ga sa p + 2) % 3 := g
    show ga sa p = (gb sb w + 1) % 3
    omega
  have key : ∀ X : Int, (L : Int) * X ≤ b → (su fun w => bi (!Nat.beq (gb sb w) (gb sb q) && !Nat.beq (off D sb sa w p) 0)) ≤ (su fun w => bi (Nat.beq (gb sb w) (pl (ga sa p) 2) && !Nat.beq (off D sb sa w p) 0)) + X →
      (L : Int) * (su fun w => bi (!Nat.beq (gb sb w) (gb sb q) && !Nat.beq (off D sb sa w p) 0)) ≤ 2 * b := by
    intro X h1 h2
    have h3 := Int.mul_le_mul_of_nonneg_left h2 (by omega : 0 ≤ (L : Int))
    rw [Int.mul_add] at h3; omega
  unfold inv at hv
  rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hp : gb sb q = ga sa p := by have := h.rb q; have := h.ra p; unfold ga gb; omega
    have r : lf (LA D sa) p ≤ su fun t => bi (IV D sb sa q t) := su_le fun t => bi_le fun r => (IV_iff q t).2 (by
      have g := (LA_iff t p).1 r
      unfold la at g; unfold inv; omega)
    have g := half o.rev p (by omega) size (Int.le_trans (Int.mul_le_mul_of_nonneg_left r (by omega)) (by omega))
    refine key _ (h.right_a p g) (two_groups _ _ fun w e => ?_)
    rw [hp] at e
    exact (mod_cases (gb_lt sb w) ip e).symm
  · have hp : gb sb q = pl (ga sa p) 1 := by
      have := h.rb q; have := h.ra p
      show sb q / 2 % 3 = (sa p / 2 + 1) % 3
      omega
    have r : rg (LA D sa) p ≤ su fun t => bi (IV D sb sa q t) := su_le fun t => bi_le fun r => (IV_iff q t).2 (by
      have g := (LA_iff p t).1 r
      unfold la at g; unfold inv; omega)
    have g := half o p (by omega) size (by omega)
    refine key _ (h.left_a p g) (two_groups _ _ fun w e => ?_)
    rw [hp] at e
    have := gb_lt sb w
    have e : gb sb w ≠ (ga sa p + 1) % 3 := e
    show gb sb w = (ga sa p + 2) % 3 ∨ gb sb w = ga sa p
    omega
end

/-! ## The sum -/
/-- the numbers for a pair in the wrong order -/
theorem swap_ineq {a b L b0 b1 b2 a0 a1 a2 G0 G1 G2 F0 F1 F2 T IT FF GG Ip Iq : Int} (ha : 100 ≤ a) (hb : 100 ≤ b) (hL : 1000 ≤ L)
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
theorem Close.swap (h : Close L a b D sb sa) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (hL : 1000 ≤ L) (ha : 100 ≤ a) (hb : 100 ≤ b) (q : Fin n) (p : Fin m) (hq : IV D sb sa q p = true) :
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
  have := swap_ineq (a := a) (b := b) (L := L) (by omega) (by omega) (by omega) (h.sb_int hL jq) (h.sb_int hL (lt (gb sb q) 1)) (h.sb_int hL (lt (gb sb q) 2)) (h.sa_int hL ip) (h.sa_int hL (lt (ga sa p) 1)) (h.sa_int hL (lt (ga sa p) 2))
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
