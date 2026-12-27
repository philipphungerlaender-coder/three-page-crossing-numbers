import BookCrossing.Exact.Both
import BookCrossing.Lower.Side
/-!
# Few vertices with wrong edges to `B_c`

If the surplus is not too large, only few vertices of `A_{c+2}` have a wrong edge to the group `B_c`, except for those near the end of `A_{c+2}` (`Main.clean`): almost every vertex of `B_c` needs a wrong edge to `A_{c+2}`,
and these edges are in conflict.

After that, the losses on one side are at most one half of the costs of the words, up to a small number (`Main.loss_a`, `Main.loss_b`).
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem absorb_sum {n : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool} (o : Ord J R) (c : Nat) (W : Fin n → Fin n → Int) (X : Fin n → Int) (hX : ∀ w, J w ≠ c → X w = 0) {N0 E : Int} (hN : 0 ≤ N0) (hE : 0 ≤ E)
    (h1 : ∀ w, J w = c → N0 ≤ lf R w → X w ≤ su fun v => bi (R v w) * W v w) (h2 : ∀ w, J w = c → lf R w < N0 → X w ≤ (su fun v => bi (R v w) * W v w) + E) :
    su X ≤ (su fun v => su fun w => bi (R v w) * (bi (Nat.beq (J v) c) * W v w)) + 2 * N0 * E := by
  have k := absorb o c X (fun w => su fun v => bi (R v w) * W v w) hN hE h1 h2
  have e1 : (su fun w => bi (Nat.beq (J w) c) * X w) = su X := su_congr fun w => by
    by_cases g : J w = c
    · rw [beq_iff.2 g, bi_true (p := true) rfl, Int.one_mul]
    · rw [hX w g, Int.mul_zero]
  have e2 : (su fun w => bi (Nat.beq (J w) c) * su fun v => bi (R v w) * W v w) = su fun v => su fun w => bi (R v w) * (bi (Nat.beq (J v) c) * W v w) := by
    rw [su_comm fun v w => bi (R v w) * (bi (Nat.beq (J v) c) * W v w)]
    refine su_congr fun w => ?_
    rw [← su_smul]
    refine su_congr fun v => ?_
    rw [Int.mul_left_comm]
    exact bi_mul_congr fun r => by rw [o.grp v w r]
  rw [e1, e2] at k
  exact k

/-! ## Numbers -/
theorem few_pairs {u b P T : Int} (hb : 1000 ≤ b) (e : u * u = u + 2 * P) (h1 : 4 * P ≤ T) (h2 : 100 * T ≤ b * b) : 10 * u ≤ b := by
  rcases (by omega : 10 * u ≤ b ∨ b + 1 ≤ 10 * u) with g | g
  · exact g
  · exfalso
    have p := Int.mul_le_mul g (by omega : b - 9 ≤ 10 * u - 10) (by omega) (by omega)
    have q := Int.mul_le_mul_of_nonneg_right hb (by omega : 0 ≤ b)
    grind
/-- a vertex near the beginning of its group -/
theorem near_num {k y : Int} (hk : 0 ≤ k) (hy : 0 ≤ y) : 8 * (k * y) ≤ 2 * ((y - 1) * y) + 8 * ((k + 1) * (k + 1)) := by
  have := mul_self_nonneg (y - 2 * k - 1)
  grind
theorem near_num' {k y : Int} (hy : 0 ≤ y) : 8 * (k * y) ≤ 2 * (y * (y + 1)) + 8 * (k * k) := by
  have := mul_self_nonneg (y - 2 * k)
  grind
theorem far_num {k l y : Int} (h : 2 * k ≤ l) (hy : 0 ≤ y) (hl : 0 ≤ l) : 8 * (k * y) ≤ l * (2 * (y * (y + 1))) := by
  have h1 := Int.mul_le_mul_of_nonneg_right h hy
  have h2 : y ≤ y * y := by
    rcases (by omega : y = 0 ∨ 1 ≤ y) with g | g
    · rw [g]; decide
    · have := Int.mul_le_mul_of_nonneg_right g hy; omega
  have h3 := Int.mul_le_mul_of_nonneg_left h2 hl
  grind
theorem far_num' {k l y : Int} (h : 2 * k ≤ l) (hy : 0 ≤ y) (hl : 0 ≤ l) : 8 * (k * y) ≤ l * (4 * (y * y)) := by
  have h1 := Int.mul_le_mul_of_nonneg_right h hy
  have h2 : y ≤ y * y := by
    rcases (by omega : y = 0 ∨ 1 ≤ y) with g | g
    · rw [g]; decide
    · have := Int.mul_le_mul_of_nonneg_right g hy; omega
  have h3 := Int.mul_le_mul_of_nonneg_left h2 hl
  grind
/-- the word of two vertices of `A_{c+2}`, the first of which has no wrong edge to `B_c` -/
theorem word_a {μ τ β y y' : Int} (hβ : β = 0 ∨ β = 1) : wt3 (-β - (y' + y) + 0) (-μ - (0 + 0) + y') (-τ + 0 + y) = 4 * (y * y + y * y' + y' * y' + (β - τ) * y + (β - μ) * y') + 2 * (μ * μ - μ) + 2 * (τ * τ - τ) := by
  unfold wt3
  rcases hβ with rfl | rfl <;> grind

section
variable {m n L a b : Nat} {C : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int}
/-- the vertices of `A_{c+2}` with a wrong edge to `B_c`, except those near the end -/
def TT (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (a c : Nat) : Int :=
  su fun s => bi (Nat.beq (ga sa s) (pl c 2) && (!decide (yr (gb sb) (ga sa) (off D sb sa) s = 0) && !decide (8 * rg (LA D sa) s < (a : Int))))
/-- the words of the vertices of `A_{c+2}` -/
theorem Main.XA2 (h : Main C L a b D sb sa c μ τ β) {s t : Fin m} (r : LA D sa s t = true) (js : ga sa s = pl c 2) : XA D sb sa b s t =
    wt3 (-β - (sig' (gb sb) (ga sa) (off D sb sa) t + sig (gb sb) (ga sa) (off D sb sa) t) + mu' (gb sb) (ga sa) (off D sb sa) s)
      (-μ - (mu (gb sb) (ga sa) (off D sb sa) s + mu' (gb sb) (ga sa) (off D sb sa) s) + sig' (gb sb) (ga sa) (off D sb sa) t)
      (-τ + mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t) := by
  have pp := pl_12 h.hc
  rw [h.few.near.XA_eq r, js, pp.2.2.1, pp.2.2.2, h.u0, h.u1, h.u2]
theorem Main.μ01 (h : Main C L a b D sb sa c μ τ β) : (μ = 0 ∨ μ = 1) ∧ (τ = 0 ∨ τ = 1) ∧ (β = 0 ∨ β = 1) := by
  have := h.hμ
  have := h.hτ
  have := h.hβ
  omega
/-- the same if the first vertex has no wrong edge to `B_c` -/
theorem Main.XA_clean (h : Main C L a b D sb sa c μ τ β) {s t : Fin m} (r : LA D sa s t = true) (js : ga sa s = pl c 2) (hs : yr (gb sb) (ga sa) (off D sb sa) s = 0) : XA D sb sa b s t =
    4 * (sig (gb sb) (ga sa) (off D sb sa) t * sig (gb sb) (ga sa) (off D sb sa) t + sig (gb sb) (ga sa) (off D sb sa) t * sig' (gb sb) (ga sa) (off D sb sa) t
      + sig' (gb sb) (ga sa) (off D sb sa) t * sig' (gb sb) (ga sa) (off D sb sa) t + (β - τ) * sig (gb sb) (ga sa) (off D sb sa) t + (β - μ) * sig' (gb sb) (ga sa) (off D sb sa) t) := by
  have z := no_edges_a.1 hs
  obtain ⟨m1, m2, m3⟩ := h.μ01
  rw [h.XA2 r js, z.1, z.2, word_a m3]
  rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl <;> grind

theorem Main.sizes (h : Main C L a b D sb sa c μ τ β) : gs (ga sa) c = a - 2 ∧ gs (ga sa) (pl c 1) = a ∧ gs (ga sa) (pl c 2) = a ∧ gs (gb sb) c = b - μ ∧ gs (gb sb) (pl c 1) = b - τ ∧ gs (gb sb) (pl c 2) = b - β := by
  have h1 := h.t0
  have h2 := h.t1
  have h3 := h.t2
  have h4 := h.u0
  have h5 := h.u1
  have h6 := h.u2
  unfold dev at h1 h2 h3 h4 h5 h6
  omega
theorem sql_le : 4 * (Q4 fun v w s t => bi (SL D sb sa v w s t)) ≤ surplus D sb sa a b := by
  have := surplus_parts (D := D) (sb := sb) (sa := sa) (a := a) (b := b)
  unfold surplus; omega
theorem sxb_le (h : Close L a b D sb sa) {j : Nat} (hj : j < 3) : SXB D sb sa a j ≤ surplus D sb sa a b := by
  have e := h.surplus_eq
  have b0 := SXB_nonneg (D := D) (sb := sb) (sa := sa) a 0
  have b1 := SXB_nonneg (D := D) (sb := sb) (sa := sa) a 1
  have b2 := SXB_nonneg (D := D) (sb := sb) (sa := sa) a 2
  have a0 := SXA_nonneg (D := D) (sb := sb) (sa := sa) b 0
  have a1 := SXA_nonneg (D := D) (sb := sb) (sa := sa) b 1
  have a2 := SXA_nonneg (D := D) (sb := sb) (sa := sa) b 2
  have r0 := SQR_nonneg (D := D) (sb := sb) (sa := sa) 0
  have r1 := SQR_nonneg (D := D) (sb := sb) (sa := sa) 1
  have r2 := SQR_nonneg (D := D) (sb := sb) (sa := sa) 2
  have l0 := SQL_nonneg (D := D) (sb := sb) (sa := sa) 0
  have l1 := SQL_nonneg (D := D) (sb := sb) (sa := sa) 1
  have l2 := SQL_nonneg (D := D) (sb := sb) (sa := sa) 2
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega

/-- **The conflict** between the edges from `A_i` to `B_{i+1}` and back. -/
theorem Close.clash_sums (h : Close L a b D sb sa) (hL : 1000 ≤ L) (hI : ∀ q p, IV D sb sa q p = false) {i : Nat} (hi : i < 3) :
    (b : Int) * a ≤ 1000 * (Q4 fun v w s t => bi (SL D sb sa v w s t)) ∨
      (su fun s => bi (Nat.beq (ga sa s) i && (!decide (yr (gb sb) (ga sa) (off D sb sa) s = 0) && !decide (8 * rg (LA D sa) s < (a : Int))))) *
        (1000 * (su fun t => bi (Nat.beq (gb sb t) (pl i 1) && (!decide (xl (gb sb) (ga sa) (off D sb sa) t = 0) && !decide (8 * lf (LB D sb) t < (b : Int))))) - b) ≤ 1000 * Q4 fun v w s t => bi (SL D sb sa v w s t) := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have pp := pl_12 hi
  have c := conflict (f := fun s v => off D sb sa v s) oa ob (j := i) (i := pl i 1) (a := b) (b := a) (L := L) (by omega) (by omega) (by omega)
    (fun v r g => by have := h.right_a v g; unfold yr at this; rw [r] at this; exact this)
    (fun t r g => by have := h.left_b t g; unfold xl at this; rw [r, pp.2.1] at this; exact this)
    (fun v => Nat.beq (ga sa v) i && (!decide (yr (gb sb) (ga sa) (off D sb sa) v = 0) && !decide (8 * rg (LA D sa) v < (a : Int))))
    (fun t => Nat.beq (gb sb t) (pl i 1) && (!decide (xl (gb sb) (ga sa) (off D sb sa) t = 0) && !decide (8 * lf (LB D sb) t < (b : Int))))
    (fun v r => by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff] at r
      obtain ⟨r1, r2, r3⟩ := r
      have r4 : 0 ≤ yr (gb sb) (ga sa) (off D sb sa) v := su_nonneg fun _ => bi_nonneg _
      refine ⟨r1, by omega, ?_⟩
      have : 1 ≤ yr (gb sb) (ga sa) (off D sb sa) v := by omega
      unfold yr at this; rw [r1] at this; exact this)
    (fun v r => by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff] at r
      obtain ⟨r1, r2, r3⟩ := r
      have r4 : 0 ≤ xl (gb sb) (ga sa) (off D sb sa) v := su_nonneg fun _ => bi_nonneg _
      refine ⟨r1, by omega, ?_⟩
      have : 1 ≤ xl (gb sb) (ga sa) (off D sb sa) v := by omega
      unfold xl at this; rw [r1, pp.2.1] at this; exact this)
  have le : (Q4 fun s t v w => bi (SK (ga sa) (gb sb) (LA D sa) (LB D sb) (fun s v => off D sb sa v s) i (pl i 1) s t v w)) ≤ Q4 fun v w s t => bi (SL D sb sa v w s t) := by
    have e : (Q4 fun v w s t => bi (SL D sb sa v w s t)) = Q4 fun s t v w => bi (SL D sb sa v w s t) := q4_out _
    rw [e]
    refine su_le fun s => su_le fun t => su_le fun v => su_le fun w => bi_le fun r => ?_
    unfold SK at r
    have r := Bool.and_eq_true_iff.1 r
    have r1 := Bool.and_eq_true_iff.1 r.1
    have r2 := Bool.and_eq_true_iff.1 r.2
    have r3 := Bool.and_eq_true_iff.1 r2.1
    have e1 := beq_iff.1 r1.1
    have e2 := beq_iff.1 r1.2
    have e3 := oa.grp s t r3.1
    unfold SL nL
    rw [nov_false hI, r3.1, r3.2, r2.2, ← e3, e2, e1, Nat.beq_refl]; rfl
  omega

/-- **Few vertices of `A_{c+2}` have a wrong edge to `B_c`.** -/
theorem Main.clean (h : Main C L a b D sb sa c μ τ β) (hL : 1000 ≤ L) (hb : 1000 ≤ b) (h1 : 250 * surplus D sb sa a b < a * b) (h2 : 100 * surplus D sb sa a b ≤ b * b) :
    b * TT D sb sa a c ≤ surplus D sb sa a b := by
  have hN := h.few.near
  have ob := ord_b (D := D) hN.rb
  have pp := pl_12 h.hc
  have sz := h.sizes
  have hm := h.hμ
  have hbe := h.hβ
  -- the vertices of `B_c` without wrong edges to `A_{c+2}`
  have k := pairs_in ob (fun w => Nat.beq (gb sb w) c && decide (xl (gb sb) (ga sa) (off D sb sa) w = 0)) c fun w r => beq_iff.1 (Bool.and_eq_true_iff.1 r).1
  have u : 4 * (su fun v => su fun w => bi (LB D sb v w) * bi ((Nat.beq (gb sb v) c && decide (xl (gb sb) (ga sa) (off D sb sa) v = 0)) && (Nat.beq (gb sb w) c && decide (xl (gb sb) (ga sa) (off D sb sa) w = 0)))) ≤ SXB D sb sa a c := by
    unfold SXB
    rw [← su_smul]
    refine su_le fun v => ?_
    rw [← su_smul]
    refine su_le fun w => ?_
    rw [Int.mul_left_comm]
    refine bi_mul_le fun r => ?_
    cases e : ((Nat.beq (gb sb v) c && decide (xl (gb sb) (ga sa) (off D sb sa) v = 0)) && (Nat.beq (gb sb w) c && decide (xl (gb sb) (ga sa) (off D sb sa) w = 0)))
    · exact Int.mul_nonneg (bi_nonneg _) (XB_nonneg _ _)
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff] at e
      have z := no_edges.2 e.2.2
      have ev := edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) v
      rw [hN.XB_eq r, e.1.1, Nat.beq_refl, bi_true (p := true) rfl, z.1, z.2, h.t0]
      by_cases g : wt3 (-2 - (rho (gb sb) (ga sa) (off D sb sa) v + rho' (gb sb) (ga sa) (off D sb sa) v) + 0) (dev (ga sa) a (pl c 1) + rho (gb sb) (ga sa) (off D sb sa) v + 0) (dev (ga sa) a (pl c 2) - (0 + 0) + rho' (gb sb) (ga sa) (off D sb sa) v) < 4
      · have := (wt3_zero g).1; omega
      · omega
  have s1 := sxb_le (b := b) hN h.hc
  have u1 := few_pairs (by omega) k u (by omega : 100 * SXB D sb sa a c ≤ b * b)
  -- the other ones
  have g1 := split_group (gb sb) c fun w => decide (xl (gb sb) (ga sa) (off D sb sa) w = 0)
  have g2 := cut_ends (gb sb) c (fun w => !decide (xl (gb sb) (ga sa) (off D sb sa) w = 0)) fun w => decide (8 * lf (LB D sb) w < (b : Int))
  have g3 := few_ends ob c (B := b) (by omega)
  have sl := sql_le (D := D) (sb := sb) (sa := sa) (a := a) (b := b)
  have cl := hN.clash_sums hL h.few.hI (pl_lt c 2)
  rw [pp.2.2.1] at cl
  have q0 : 0 ≤ TT D sb sa a c := su_nonneg fun _ => bi_nonneg _
  rcases cl with q | q
  · rw [Int.mul_comm (b : Int)] at q; omega
  · have q : TT D sb sa a c * (1000 * (su fun t => bi (Nat.beq (gb sb t) c && (!decide (xl (gb sb) (ga sa) (off D sb sa) t = 0) && !decide (8 * lf (LB D sb) t < (b : Int))))) - b) ≤ 1000 * Q4 fun v w s t => bi (SL D sb sa v w s t) := q
    have q1 := Int.mul_le_mul_of_nonneg_left (by omega : 250 * (b : Int) ≤ 1000 * (su fun t => bi (Nat.beq (gb sb t) c && (!decide (xl (gb sb) (ga sa) (off D sb sa) t = 0) && !decide (8 * lf (LB D sb) t < (b : Int))))) - b) q0
    have q2 : TT D sb sa a c * (250 * (b : Int)) = 250 * (b * TT D sb sa a c) := by grind
    omega

/-- the number of vertices before `t` without a wrong edge to `B_c` -/
theorem Main.clean_before (h : Main C L a b D sb sa c μ τ β) (ha : 100 ≤ a) {t : Fin m} (jt : ga sa t = pl c 2) :
    (lf (LA D sa) t - TT D sb sa a c ≤ su fun s => bi (LA D sa s t) * bi (decide (yr (gb sb) (ga sa) (off D sb sa) s = 0))) ∨
      (a : Int) - 2 * TT D sb sa a c ≤ 2 * su fun s => bi (LA D sa s t) * bi (decide (yr (gb sb) (ga sa) (off D sb sa) s = 0)) := by
  have oa := ord_a (D := D) h.few.near.ra
  by_cases g : (a : Int) ≤ 8 * rg (LA D sa) t
  · left
    unfold lf TT
    rw [← su_sub]
    refine su_le fun s => ?_
    cases r : LA D sa s t
    · have := bi_nonneg (Nat.beq (ga sa s) (pl c 2) && (!decide (yr (gb sb) (ga sa) (off D sb sa) s = 0) && !decide (8 * rg (LA D sa) s < (a : Int))))
      rw [bi_false (p := false) rfl]; omega
    · have js := (oa.grp s t r).trans jt
      have := oa.rg_lt r
      rw [beq_iff.2 js, decide_eq_false (by omega : ¬8 * rg (LA D sa) s < (a : Int))]
      cases decide (yr (gb sb) (ga sa) (off D sb sa) s = 0) <;> decide
  · right
    have sz := oa.size t
    rw [jt, h.sizes.2.2.1] at sz
    have few := few_ends oa.rev (pl c 2) (B := a) (by omega)
    have few : 4 * (su fun v => bi (Nat.beq (ga sa v) (pl c 2) && decide (8 * rg (LA D sa) v < (a : Int)))) ≤ (a : Int) + 4 := few
    have k : lf (LA D sa) t ≤ (su fun s => bi (LA D sa s t) * bi (decide (yr (gb sb) (ga sa) (off D sb sa) s = 0))) + TT D sb sa a c +
        su fun v => bi (Nat.beq (ga sa v) (pl c 2) && decide (8 * rg (LA D sa) v < (a : Int))) := by
      unfold lf TT
      rw [← su_add, ← su_add]
      refine su_le fun s => ?_
      cases r : LA D sa s t
      · have k1 := bi_nonneg (Nat.beq (ga sa s) (pl c 2) && (!decide (yr (gb sb) (ga sa) (off D sb sa) s = 0) && !decide (8 * rg (LA D sa) s < (a : Int))))
        have k2 := bi_nonneg (Nat.beq (ga sa s) (pl c 2) && decide (8 * rg (LA D sa) s < (a : Int)))
        rw [bi_false (p := false) rfl]; omega
      · rw [beq_iff.2 ((oa.grp s t r).trans jt)]
        cases decide (yr (gb sb) (ga sa) (off D sb sa) s = 0) <;> cases decide (8 * rg (LA D sa) s < (a : Int)) <;> decide
    omega

/-- **The loss at the vertices of `A_{c+2}`** is at most one half of the costs of the words, up to a small number. -/
theorem Main.loss_a (h : Main C L a b D sb sa c μ τ β) (ha : 100 ≤ a) {p1 : Fin m} (hp : ga sa p1 = pl c 2) (_lp : lf (LA D sa) p1 = 0) {k N0 : Int} (hk : 0 ≤ k) (hT : 2 * k + TT D sb sa a c ≤ N0) (hT' : 4 * k + 2 * TT D sb sa a c ≤ a) :
    8 * (k * su fun t => bi (LA D sa p1 t) * sig (gb sb) (ga sa) (off D sb sa) t) ≤ SXA D sb sa b (pl c 2) + 2 * N0 * (8 * ((k + 1) * (k + 1))) := by
  have oa := ord_a (D := D) h.few.near.ra
  have q0 : 0 ≤ TT D sb sa a c := su_nonneg fun _ => bi_nonneg _
  have tau := h.hτ
  have hbe := h.hβ
  have e : 8 * (k * su fun t => bi (LA D sa p1 t) * sig (gb sb) (ga sa) (off D sb sa) t) = su fun t => bi (LA D sa p1 t) * (8 * (k * sig (gb sb) (ga sa) (off D sb sa) t)) := by
    rw [← su_smul, ← su_smul]; exact su_congr fun t => by grind
  rw [e]
  refine absorb_sum oa (pl c 2) (fun s t => XA D sb sa b s t) (fun t => bi (LA D sa p1 t) * (8 * (k * sig (gb sb) (ga sa) (off D sb sa) t))) (fun t ht => ?_) (by omega) (Int.mul_nonneg (by decide) (mul_self_nonneg _)) (fun t jt lt => ?_) fun t jt lt => ?_
  · cases r : LA D sa p1 t
    · exact Int.zero_mul _
    · exact absurd ((oa.grp p1 t r).symm.trans hp) ht
  · -- many vertices before `t`
    have y0 := (edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) t).2.2.1
    have cb := h.clean_before ha jt
    have k1 : (su fun s => bi (LA D sa s t) * bi (decide (yr (gb sb) (ga sa) (off D sb sa) s = 0))) * (4 * (sig (gb sb) (ga sa) (off D sb sa) t * sig (gb sb) (ga sa) (off D sb sa) t)) ≤ su fun s => bi (LA D sa s t) * XA D sb sa b s t := by
      rw [← su_smul']
      refine su_le fun s => ?_
      rw [Int.mul_assoc]
      refine bi_mul_le fun r => ?_
      by_cases g : yr (gb sb) (ga sa) (off D sb sa) s = 0
      · have y1 := (edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) t).2.2.2
        have hm := h.hμ
        rw [decide_eq_true g, bi_true (p := true) rfl, Int.one_mul, h.XA_clean r ((oa.grp s t r).trans jt) g]
        have p1 := Int.mul_nonneg y0 y1
        have p2 := Int.mul_nonneg y1 y1
        have p3 := Int.mul_nonneg (by omega : 0 ≤ β - τ) y0
        have p4 := Int.mul_nonneg (by omega : 0 ≤ β - μ) y1
        omega
      · rw [decide_eq_false g, bi_false (p := false) rfl, Int.zero_mul]; exact XA_nonneg _ _
    have k2 := far_num' (k := k) (l := su fun s => bi (LA D sa s t) * bi (decide (yr (gb sb) (ga sa) (off D sb sa) s = 0))) (y := sig (gb sb) (ga sa) (off D sb sa) t) (by omega) y0 (by omega)
    have k3 := Int.mul_le_mul_of_nonneg_right (bi_01 (LA D sa p1 t)).2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 8) (Int.mul_nonneg hk y0))
    omega
  · -- the first vertices
    have y0 := (edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) t).2.2.1
    have nn : ∀ s, 0 ≤ bi (LA D sa s t) * XA D sb sa b s t := fun s => Int.mul_nonneg (bi_nonneg _) (XA_nonneg _ _)
    have sq := mul_self_nonneg (k + 1)
    cases r : LA D sa p1 t
    · have := su_nonneg nn
      rw [bi_false (p := false) rfl]; omega
    · have k1 := su_ge nn p1
      rw [r, bi_true (p := true) rfl, Int.one_mul, h.XA2 r hp] at k1
      have k2 := near_num hk y0
      have m0 := (edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) p1).1
      have k3 : 2 * ((sig (gb sb) (ga sa) (off D sb sa) t - 1) * sig (gb sb) (ga sa) (off D sb sa) t) ≤ 2 * ((-τ + mu (gb sb) (ga sa) (off D sb sa) p1 + sig (gb sb) (ga sa) (off D sb sa) t) * (-τ + mu (gb sb) (ga sa) (off D sb sa) p1 + sig (gb sb) (ga sa) (off D sb sa) t + 1)) := by
        rcases (by omega : sig (gb sb) (ga sa) (off D sb sa) t = 0 ∨ 1 ≤ sig (gb sb) (ga sa) (off D sb sa) t) with g | g
        · rw [g]
          have := mul_succ_nonneg (-τ + mu (gb sb) (ga sa) (off D sb sa) p1 + 0)
          omega
        · have := Int.mul_le_mul (by omega : sig (gb sb) (ga sa) (off D sb sa) t - 1 ≤ -τ + mu (gb sb) (ga sa) (off D sb sa) p1 + sig (gb sb) (ga sa) (off D sb sa) t) (by omega : sig (gb sb) (ga sa) (off D sb sa) t ≤ -τ + mu (gb sb) (ga sa) (off D sb sa) p1 + sig (gb sb) (ga sa) (off D sb sa) t + 1) y0 (by omega)
          omega
      have k4 : 2 * ((-τ + mu (gb sb) (ga sa) (off D sb sa) p1 + sig (gb sb) (ga sa) (off D sb sa) t) * (-τ + mu (gb sb) (ga sa) (off D sb sa) p1 + sig (gb sb) (ga sa) (off D sb sa) t + 1)) ≤
          wt3 (-β - (sig' (gb sb) (ga sa) (off D sb sa) t + sig (gb sb) (ga sa) (off D sb sa) t) + mu' (gb sb) (ga sa) (off D sb sa) p1)
            (-μ - (mu (gb sb) (ga sa) (off D sb sa) p1 + mu' (gb sb) (ga sa) (off D sb sa) p1) + sig' (gb sb) (ga sa) (off D sb sa) t)
            (-τ + mu (gb sb) (ga sa) (off D sb sa) p1 + sig (gb sb) (ga sa) (off D sb sa) t) := by
        have h0 := mul_succ_nonneg (-β - (sig' (gb sb) (ga sa) (off D sb sa) t + sig (gb sb) (ga sa) (off D sb sa) t) + mu' (gb sb) (ga sa) (off D sb sa) p1)
        have h1 := mul_succ_nonneg (-μ - (mu (gb sb) (ga sa) (off D sb sa) p1 + mu' (gb sb) (ga sa) (off D sb sa) p1) + sig' (gb sb) (ga sa) (off D sb sa) t)
        unfold wt3; omega
      rw [bi_true (p := true) rfl]
      omega

/-- **The loss at the vertices of `B_{c+1}`** is at most one half of the costs of the words, up to a constant. -/
theorem Main.loss_b (h : Main C L a b D sb sa c μ τ β) {p1 : Fin m} (hp : ga sa p1 = pl c 2) (lp : lf (LA D sa) p1 = 0) :
    8 * (su fun v => su fun w => bi (LB D sb v w) * (bi (OL (gb sb) (ga sa) (off D sb sa) v p1) * lam (gb sb) (ga sa) (off D sb sa) w)) ≤ SXB D sb sa a (pl c 1)
      + 2 * (2 * ct (OL (gb sb) (ga sa) (off D sb sa))) * (8 * (ct (OL (gb sb) (ga sa) (off D sb sa)) * ct (OL (gb sb) (ga sa) (off D sb sa)))) := by
  have ob := ord_b (D := D) h.few.near.rb
  have k0 := ct_nonneg (OL (gb sb) (ga sa) (off D sb sa))
  have ek : ct (OL (gb sb) (ga sa) (off D sb sa)) = su fun q => bi (OL (gb sb) (ga sa) (off D sb sa) q p1) := su_congr fun q => by
    have := only (P := fun p => OL (gb sb) (ga sa) (off D sb sa) q p) (p1 := p1) (fun p r => h.ol_first hp lp r) fun _ => 1
    simp only [Int.mul_one] at this; exact this
  have e : 8 * (su fun v => su fun w => bi (LB D sb v w) * (bi (OL (gb sb) (ga sa) (off D sb sa) v p1) * lam (gb sb) (ga sa) (off D sb sa) w)) =
      su fun w => 8 * ((su fun v => bi (LB D sb v w) * bi (OL (gb sb) (ga sa) (off D sb sa) v p1)) * lam (gb sb) (ga sa) (off D sb sa) w) := by
    rw [su_comm fun v w => bi (LB D sb v w) * (bi (OL (gb sb) (ga sa) (off D sb sa) v p1) * lam (gb sb) (ga sa) (off D sb sa) w), ← su_smul]
    refine su_congr fun w => congrArg (8 * ·) ?_
    rw [← su_smul']; exact su_congr fun v => (Int.mul_assoc _ _ _).symm
  have le : ∀ w, 0 ≤ (su fun v => bi (LB D sb v w) * bi (OL (gb sb) (ga sa) (off D sb sa) v p1)) ∧ (su fun v => bi (LB D sb v w) * bi (OL (gb sb) (ga sa) (off D sb sa) v p1)) ≤ ct (OL (gb sb) (ga sa) (off D sb sa)) := fun w => by
    refine ⟨su_nonneg fun v => Int.mul_nonneg (bi_nonneg _) (bi_nonneg _), ?_⟩
    rw [ek]
    exact su_le fun v => by have := Int.mul_le_mul_of_nonneg_right (bi_01 (LB D sb v w)).2 (bi_nonneg (OL (gb sb) (ga sa) (off D sb sa) v p1)); omega
  have pair : ∀ v w, LB D sb v w = true → gb sb w = pl c 1 → 2 * (lam (gb sb) (ga sa) (off D sb sa) w * (lam (gb sb) (ga sa) (off D sb sa) w + 1)) ≤ XB D sb sa a v w := fun v w r jw => by
    have ev := edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) v
    have ew := edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) w
    rw [h.XB1 r ((ob.grp v w r).trans jw)]
    exact word_lam _ _ ev.1 ew.2.2.1
  have cost : ∀ w, gb sb w = pl c 1 → lf (LB D sb) w * (2 * (lam (gb sb) (ga sa) (off D sb sa) w * (lam (gb sb) (ga sa) (off D sb sa) w + 1))) ≤ su fun v => bi (LB D sb v w) * XB D sb sa a v w := fun w jw => by
    unfold lf
    rw [← su_smul']
    exact su_le fun v => bi_mul_le fun r => pair v w r jw
  rw [e]
  refine absorb_sum ob (pl c 1) (fun v w => XB D sb sa a v w) (fun w => 8 * ((su fun v => bi (LB D sb v w) * bi (OL (gb sb) (ga sa) (off D sb sa) v p1)) * lam (gb sb) (ga sa) (off D sb sa) w)) (fun w jw => ?_) (by omega) (Int.mul_nonneg (by decide) (mul_self_nonneg _)) (fun w jw lw => ?_) fun w jw lw => ?_
  · have z : (su fun v => bi (LB D sb v w) * bi (OL (gb sb) (ga sa) (off D sb sa) v p1)) = 0 := su_zero fun v => by
      cases r : LB D sb v w
      · exact Int.zero_mul _
      · cases r2 : OL (gb sb) (ga sa) (off D sb sa) v p1
        · exact Int.mul_zero _
        · exact absurd ((ob.grp v w r).symm.trans (h.hO v p1 r2).1) jw
    rw [z, Int.zero_mul]; rfl
  · have y0 := (edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) w).2.2.1
    have k1 := Int.mul_le_mul_of_nonneg_right (le w).2 y0
    have k2 := far_num (k := ct (OL (gb sb) (ga sa) (off D sb sa))) lw y0 (lf_nonneg w)
    have := cost w jw
    omega
  · have y0 := (edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) w).2.2.1
    have k1 := Int.mul_le_mul_of_nonneg_right (le w).2 y0
    have c1 := cost w jw
    rcases (by have := lf_nonneg (R := LB D sb) w; omega : lf (LB D sb) w = 0 ∨ 1 ≤ lf (LB D sb) w) with g | g
    · have z : (su fun v => bi (LB D sb v w) * bi (OL (gb sb) (ga sa) (off D sb sa) v p1)) = 0 := by
        have q := su_le (F := fun v => bi (LB D sb v w) * bi (OL (gb sb) (ga sa) (off D sb sa) v p1)) (G := fun v => bi (LB D sb v w)) fun v => by
          have := Int.mul_le_mul_of_nonneg_left (bi_01 (OL (gb sb) (ga sa) (off D sb sa) v p1)).2 (bi_nonneg (LB D sb v w)); omega
        have g : (su fun v => bi (LB D sb v w)) = 0 := g
        have := (le w).1; omega
      have := mul_self_nonneg (ct (OL (gb sb) (ga sa) (off D sb sa)))
      rw [g, Int.zero_mul] at c1
      rw [z, Int.zero_mul]; omega
    · have k2 := near_num' (k := ct (OL (gb sb) (ga sa) (off D sb sa))) y0
      have k3 := Int.mul_le_mul_of_nonneg_right g (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) (mul_succ_nonneg (lam (gb sb) (ga sa) (off D sb sa) w)))
      omega
end
end BookCrossing.Stable
