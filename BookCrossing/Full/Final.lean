import BookCrossing.Full.Split
import BookCrossing.Any.Step5
/-!
# Drawings close to the normal drawing have at least as many crossings as the construction

This holds if neither `m` nor `n` leaves the remainder 1 modulo 3, and also if `m` is divisible by 3 and `n > m` leaves the remainder 1.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- the numbers at the end -/
theorem final_exact {L c nb na pb pa SB SA Q NX Z N N1 N2 N3 N4 W1 W2 W3 W4 A1 A2 e2 h2 u v Ta Tb : Int} (hL : 1000000 ≤ L)
    (h1 : 2 * SB + 2 * SA + 4 * Q ≤ 4 * c + 4 * (nb * na) + 4 * NX) (h2' : nb * (2 * Ta) + pb ≤ 2 * SB) (h3 : na * (2 * Tb) + pa ≤ 2 * SA)
    (h4 : A1 + A2 + ((W1 - 20 * (u + v) * N1) + (W2 - 20 * (u + v) * N2)) + ((W3 - 20 * (u + v) * N3) + (W4 - 20 * (u + v) * N4)) ≤ pb + pa + 4 * Q)
    (h5 : NX ≤ 2 * (Z * N) + N * N) (hZ : Z ≤ 2) (hN : N = N1 + N2 + (N3 + N4)) (hN0 : 0 ≤ N)
    (w1 : L * (N1 * N1) ≤ 6 * W1) (w2 : L * (N2 * N2) ≤ 6 * W2) (w3 : L * (N3 * N3) ≤ 6 * W3) (w4 : L * (N4 * N4) ≤ 6 * W4) (h8 : 2 * nb = Tb + h2) (h9 : 2 * na = Ta + e2)
    (hAB : 12 * (e2 * h2) ≤ u * u + v * v) (g1 : 2 * (v * v) ≤ 9 * A1) (g2 : 2 * (u * u) ≤ 9 * A2) :
    Ta * Tb ≤ 4 * c := by
  -- few wrong edges
  have m1 := Int.le_trans (Int.mul_le_mul_of_nonneg_right hL (mul_self_nonneg N1)) w1
  have m2 := Int.le_trans (Int.mul_le_mul_of_nonneg_right hL (mul_self_nonneg N2)) w2
  have m3 := Int.le_trans (Int.mul_le_mul_of_nonneg_right hL (mul_self_nonneg N3)) w3
  have m4 := Int.le_trans (Int.mul_le_mul_of_nonneg_right hL (mul_self_nonneg N4)) w4
  have m5 : N * N ≤ 4 * (N1 * N1 + N2 * N2 + N3 * N3 + N4 * N4) := by
    have k1 := mul_self_nonneg (N1 - N2)
    have k2 := mul_self_nonneg (N1 - N3)
    have k3 := mul_self_nonneg (N1 - N4)
    have k4 := mul_self_nonneg (N2 - N3)
    have k5 := mul_self_nonneg (N2 - N4)
    have k6 := mul_self_nonneg (N3 - N4)
    rw [hN]; grind
  have m6 : 1000000 * (N * N) ≤ 24 * (W1 + W2 + W3 + W4) := by omega
  -- pairs of wrong edges
  have n1 : NX ≤ 5 * (N * N) := by
    have k1 := Int.mul_le_mul_of_nonneg_right hZ hN0
    have k2 : N ≤ N * N := by
      rcases (by omega : N = 0 ∨ 1 ≤ N) with r | r
      · rw [r]; omega
      · have := Int.mul_le_mul_of_nonneg_right r hN0; omega
    omega
  -- the loss
  have q1 : 20 * (u * N) * 12 ≤ u * u + 14400 * (N * N) := by
    have := mul_self_nonneg (u - 120 * N); grind
  have q2 : 20 * (v * N) * 12 ≤ v * v + 14400 * (N * N) := by
    have := mul_self_nonneg (v - 120 * N); grind
  have q3 : 20 * (u + v) * N1 + 20 * (u + v) * N2 + (20 * (u + v) * N3 + 20 * (u + v) * N4) = 20 * (u * N) + 20 * (v * N) := by rw [hN]; grind
  have q4 := mul_self_nonneg u
  have q5 := mul_self_nonneg v
  have q6 := mul_self_nonneg N
  have fin : e2 * h2 + 4 * NX ≤ pb + pa + 4 * Q := by omega
  -- the main terms
  have r1 : nb * (2 * Ta) = 2 * nb * Ta := by grind
  have r2 : na * (2 * Tb) = 2 * na * Tb := by grind
  have r3 : 4 * (nb * na) = 2 * nb * (2 * na) := by grind
  rw [r1, h8] at h2'
  rw [r2, h9] at h3
  rw [r3, h8, h9] at h1
  have r4 : (Tb + h2) * Ta + (Ta + e2) * Tb - (Tb + h2) * (Ta + e2) = Ta * Tb - e2 * h2 := by grind
  omega

/-- If the sizes of the groups are not as equal as possible, one group is too large. -/
theorem sqd_small {n b : Nat} {J : Fin n → Nat} (hJ : ∀ w, J w < 3) (hd : (3 * b - n : Int) = 0 ∨ (3 * b - n : Int) = 1) :
    0 ≤ sqd J b - (3 * b - n) ∧ sqd J b - (3 * b - n) ≤ 12 * (excess J b * excess J b) := by
  have e := sqd_le hJ (b := b) (by omega)
  refine ⟨e.1, ?_⟩
  have X0 := excess_nonneg J b
  rcases hd with d | d
  · rw [d, Int.add_zero] at e; rw [d]
    have := mul_self_nonneg (excess J b)
    omega
  · rw [d] at e ⊢
    rcases (by omega : excess J b = 0 ∨ 1 ≤ excess J b) with g | g
    · have e0 := (dev_le hJ (b := b) (by omega) (by decide : 0 < 3))
      have e1 := (dev_le hJ (b := b) (by omega) (by decide : 1 < 3))
      have e2 := (dev_le hJ (b := b) (by omega) (by decide : 2 < 3))
      have s := dev_sum hJ b
      rw [g, d] at e0 e1 e2
      rw [g]
      unfold sqd
      rcases (by omega : dev J b 0 = 0 ∨ dev J b 0 = -1) with r0 | r0 <;> rcases (by omega : dev J b 1 = 0 ∨ dev J b 1 = -1) with r1 | r1 <;> rcases (by omega : dev J b 2 = 0 ∨ dev J b 2 = -1) with r2 | r2 <;>
        rw [r0, r1, r2] <;> first | (exfalso; omega) | decide
    · have h1 : (excess J b + 1) * (excess J b + 1) ≤ 2 * excess J b * (2 * excess J b) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      have h2 : 2 * excess J b * (2 * excess J b) = 4 * (excess J b * excess J b) := by grind
      omega

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- few wrong edges at every vertex of the second part -/
theorem NearAny.weight_b (h : NearAny L a b D sb sa) (O : Fin n → Fin m → Bool) (hO : ∀ q p, O q p = true → OP D sb sa q p = true) {Rb : Fin n → Fin n → Bool} (hR : Ord (gb sb) Rb) :
    (L : Int) * (ct O * ct O) ≤ 6 * su fun q => su fun p => bi (O q p) * (a * (lf Rb q + 1)) := by
  refine Int.le_trans (hR.weight (gb_lt sb) (fun q => su fun p => bi (O q p)) (fun q => su_nonneg fun _ => bi_nonneg _) (by omega) fun q => Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun p => bi_le fun r => hO q p r) (by omega)) (h.opp_b q)) ?_
  exact Int.mul_le_mul_of_nonneg_left (su_le fun q => by rw [← su_smul']; exact Int.le_refl _) (by omega)
/-- few wrong edges at every vertex of the first part -/
theorem NearAny.weight_a (h : NearAny L a b D sb sa) (O : Fin n → Fin m → Bool) (hO : ∀ q p, O q p = true → OP D sb sa q p = true) {Ra : Fin m → Fin m → Bool} (hR : Ord (ga sa) Ra) :
    (L : Int) * (ct O * ct O) ≤ 6 * su fun q => su fun p => bi (O q p) * (b * (lf Ra p + 1)) := by
  have e : ct O = su fun p => su fun q => bi (O q p) := su_comm _
  rw [e, su_comm fun q p => bi (O q p) * (b * (lf Ra p + 1))]
  refine Int.le_trans (hR.weight h.ga_lt (fun p => su fun q => bi (O q p)) (fun p => su_nonneg fun _ => bi_nonneg _) (by omega) fun p => Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun q => bi_le fun r => hO q p r) (by omega)) (h.opp_a p)) ?_
  exact Int.mul_le_mul_of_nonneg_left (su_le fun p => by rw [← su_smul']; exact Int.le_refl _) (by omega)

/-- every wrong edge between opposite groups has one of the two types -/
theorem op_types (q : Fin n) (p : Fin m) : bi (OP D sb sa q p) = bi (OL (gb sb) (ga sa) (off D sb sa) q p) + bi (OR (gb sb) (ga sa) (off D sb sa) q p) := by
  unfold OP OL OR
  rw [bi_and, bi_and, bi_and, ← Int.mul_add]
  congr 1
  have := off_lt D sb sa q p
  rcases (by omega : off D sb sa q p = 0 ∨ off D sb sa q p = 1 ∨ off D sb sa q p = 2) with e | e | e <;> rw [e] <;> rfl
theorem dx_op {v w : Fin n} {s t : Fin m} (h : DX D sb sa v s w t = true) : OP D sb sa v s = true ∧ OP D sb sa w t = true ∧ gb sb v ≠ gb sb w ∧
    ¬(off D sb sa v s = 2 ∧ off D sb sa w t = 1 ∧ gb sb w = pl (gb sb v) 2) ∧ ¬(off D sb sa v s = 1 ∧ off D sb sa w t = 2 ∧ gb sb v = pl (gb sb w) 2) := by
  unfold DX dbX dbS at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at h
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
  refine ⟨?_, ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · unfold OP; rw [Bool.and_eq_true, Bool.not_eq_true']; exact h1
  · unfold OP; rw [Bool.and_eq_true, Bool.not_eq_true']; exact h2
  · rw [e, Nat.beq_refl] at h3; exact Bool.noConfusion h3
  · rw [e.1, e.2.1, e.2.2] at h4
    simp only [Nat.beq_refl] at h4
    rcases h4 with (g | g) | g <;> exact absurd g (by decide)
  · rw [e.1, e.2.1, ← e.2.2] at h5
    simp only [Nat.beq_refl] at h5
    rcases h5 with (g | g) | g <;> exact absurd g (by decide)

/-- **The number of crossings** of a drawing close to the normal drawing, if `m` and `n` do not leave the remainder 1, or if `m` is divisible by 3 and smaller than `n`. -/
theorem NearAny.bound (h : NearAny L a b D sb sa) (hL : 1000000 ≤ L) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (ha : 1000 ≤ a) (hb : 1000 ≤ b)
    (hd : ((3 * a - m : Int) = 0 ∨ (3 * a - m : Int) = 1) ∧ ((3 * b - n : Int) = 0 ∨ (3 * b - n : Int) = 1) ∨ (3 * a - m : Int) = 0 ∧ (3 * b - n : Int) = 2 ∧ (a : Int) + 1 ≤ b) :
    tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D := by
  have hL' : 1000 ≤ L := by omega
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have x := h.up_a hL'
  have y := h.up_b hL'
  -- the sum of the local inequality
  have c1 := collectX h.rb h.ra h.obb h.oaa h.oba h.oab
  have c2 := h.combine_exact hm hn hL' ha hb
  -- the classes of wrong edges
  obtain ⟨js, js3, hjs⟩ := special_index (J := gb sb) (gb_lt sb) b
  obtain ⟨L0, L1, L2, eL, sL, vL⟩ := split_class (OL (gb sb) (ga sa) (off D sb sa)) (fun q p => decide (OL (gb sb) (ga sa) (off D sb sa) q p = true ∧ lf (LB D sb) q = 0 ∧ lf (LA D sa) p = 0 ∧ gb sb q = pl js 2)) (VL a b D sb sa)
    (fun q => a * (lf (LB D sb) q + 1)) (fun p => b * (lf (LA D sa) p + 1)) (lossFull a b sb sa) fun q p r => (h.class_L hL' ha hb hd hjs q p r).imp (fun k => ⟨decide_eq_true ⟨r, k.1⟩, k.2⟩) fun k => k
  obtain ⟨R0, R1, R2, eR, sR, vR⟩ := split_class (OR (gb sb) (ga sa) (off D sb sa)) (fun q p => decide (OR (gb sb) (ga sa) (off D sb sa) q p = true ∧ rg (LB D sb) q = 0 ∧ rg (LA D sa) p = 0 ∧ gb sb q = pl js 1)) (VR a b D sb sa)
    (fun q => a * (lf (fun x y => LB D sb y x) q + 1)) (fun p => b * (lf (fun x y => LA D sa y x) p + 1)) (lossFull a b sb sa) fun q p r => (h.class_R hL' ha hb hd hjs q p r).imp (fun k => ⟨decide_eq_true ⟨r, k.1⟩, k.2⟩) fun k => k
  have sL := fun q p r => of_decide_eq_true (sL q p r)
  have sR := fun q p r => of_decide_eq_true (sR q p r)
  have op := fun q p => op_types (D := D) (sb := sb) (sa := sa) q p
  have nn := fun (O : Fin n → Fin m → Bool) q p => bi_nonneg (O q p)
  -- the parts are wrong edges
  have part : ∀ O : Fin n → Fin m → Bool, (∀ q p, bi (O q p) ≤ bi (OP D sb sa q p)) → ∀ q p, O q p = true → OP D sb sa q p = true := by
    intro O hO q p r
    have k := hO q p
    rw [bi_true r] at k
    cases g : OP D sb sa q p
    · rw [bi_false g] at k; omega
    · rfl
  have pL1 := part L1 fun q p => by have := op q p; have := eL q p; have := eR q p; have := nn L0 q p; have := nn L2 q p; have := nn (OR (gb sb) (ga sa) (off D sb sa)) q p; omega
  have pL2 := part L2 fun q p => by have := op q p; have := eL q p; have := eR q p; have := nn L0 q p; have := nn L1 q p; have := nn (OR (gb sb) (ga sa) (off D sb sa)) q p; omega
  have pR1 := part R1 fun q p => by have := op q p; have := eL q p; have := eR q p; have := nn R0 q p; have := nn R2 q p; have := nn (OL (gb sb) (ga sa) (off D sb sa)) q p; omega
  have pR2 := part R2 fun q p => by have := op q p; have := eL q p; have := eR q p; have := nn R0 q p; have := nn R1 q p; have := nn (OL (gb sb) (ga sa) (off D sb sa)) q p; omega
  -- at most two corners
  have z1 : ct L0 ≤ 1 := one_corner ob oa L0 (pl js 2) (pl (pl js 2) 1) fun q p r => ⟨(sL q p r).2.1, (sL q p r).2.2.1, (sL q p r).2.2.2, by rw [ol_iff (sL q p r).1, (sL q p r).2.2.2]⟩
  have z2 : ct R0 ≤ 1 := one_corner ob.rev oa.rev R0 (pl js 1) (pl (pl js 1) 1) fun q p r => ⟨(sR q p r).2.1, (sR q p r).2.2.1, (sR q p r).2.2.2, by rw [or_iff (sR q p r).1, (sR q p r).2.2.2]⟩
  -- the pairs of wrong edges
  have cN : (su fun q => su fun p => bi (L1 q p) + bi (L2 q p) + (bi (R1 q p) + bi (R2 q p))) = ct L1 + ct L2 + (ct R1 + ct R2) := by
    unfold ct; simp only [su_add]
  have cZ : (su fun q => su fun p => bi (L0 q p) + bi (R0 q p)) = ct L0 + ct R0 := by
    unfold ct; simp only [su_add]
  have pp := pl_12 js3
  have c5 := pairs_bound (fun q p => bi (L0 q p) + bi (R0 q p)) (fun q p => bi (L1 q p) + bi (L2 q p) + (bi (R1 q p) + bi (R2 q p))) (fun v s w t => DX D sb sa v s w t) fun v s w t => by
    have u1 := op v s
    have u2 := eL v s
    have u3 := eR v s
    have u1' := op w t
    have u2' := eL w t
    have u3' := eR w t
    have zz : DX D sb sa v s w t = true → (bi (L0 v s) + bi (R0 v s)) * (bi (L0 w t) + bi (R0 w t)) = 0 := by
      intro r
      obtain ⟨_, _, r3, r4, r5⟩ := dx_op r
      have k1 : L0 v s = true → L0 w t = false := fun g => Bool.eq_false_iff.2 fun g' => r3 ((sL v s g).2.2.2.trans (sL w t g').2.2.2.symm)
      have k2 : R0 v s = true → R0 w t = false := fun g => Bool.eq_false_iff.2 fun g' => r3 ((sR v s g).2.2.2.trans (sR w t g').2.2.2.symm)
      have k3 : L0 v s = true → R0 w t = false := fun g => Bool.eq_false_iff.2 fun g' => r4 ⟨beq_iff.1 (Bool.and_eq_true_iff.1 (sL v s g).1).2, beq_iff.1 (Bool.and_eq_true_iff.1 (sR w t g').1).2, by
        rw [(sL v s g).2.2.2, (sR w t g').2.2.2, pp.2.2.2]⟩
      have k4 : R0 v s = true → L0 w t = false := fun g => Bool.eq_false_iff.2 fun g' => r5 ⟨beq_iff.1 (Bool.and_eq_true_iff.1 (sR v s g).1).2, beq_iff.1 (Bool.and_eq_true_iff.1 (sL w t g').1).2, by
        rw [(sR v s g).2.2.2, (sL w t g').2.2.2, pp.2.2.2]⟩
      cases g1 : L0 v s <;> cases g2 : R0 v s
      · rw [bi_false rfl]; omega
      · rw [k2 g2, k4 g2, bi_false rfl]; omega
      · rw [k1 g1, k3 g1, bi_false rfl]; omega
      · rw [k1 g1, k3 g1, bi_false rfl]; omega
    have y1 := nn L0 v s
    have y2 := nn R0 v s
    have y3 := nn L1 v s
    have y4 := nn L2 v s
    have y5 := nn R1 v s
    have y6 := nn R2 v s
    have y1' := nn L0 w t
    have y2' := nn R0 w t
    have y3' := nn L1 w t
    have y4' := nn L2 w t
    have y5' := nn R1 w t
    have y6' := nn R2 w t
    generalize hA : bi (L0 v s) + bi (R0 v s) = A at *
    generalize hB : bi (L1 v s) + bi (L2 v s) + (bi (R1 v s) + bi (R2 v s)) = B at *
    generalize hA' : bi (L0 w t) + bi (R0 w t) = A' at *
    generalize hB' : bi (L1 w t) + bi (L2 w t) + (bi (R1 w t) + bi (R2 w t)) = B' at *
    have t1 := Int.mul_nonneg (by omega : 0 ≤ A) (by omega : 0 ≤ B')
    have t2 := Int.mul_nonneg (by omega : 0 ≤ B) (by omega : 0 ≤ A')
    have t3 := Int.mul_nonneg (by omega : 0 ≤ B) (by omega : 0 ≤ B')
    show bi (DX D sb sa v s w t) ≤ A * B' + B * A' + B * B'
    cases r : DX D sb sa v s w t
    · rw [bi_false rfl]; omega
    · obtain ⟨r1, r2, _⟩ := dx_op r
      rw [bi_true r1] at u1
      rw [bi_true r2] at u1'
      have zz := zz r
      have s1 : A + B = 1 := by omega
      have s2 : A' + B' = 1 := by omega
      have : (A + B) * (A' + B') = 1 := by rw [s1, s2]; rfl
      rw [bi_true rfl]; grind
  rw [cZ, cN] at c5
  -- the weights
  have w1 := h.weight_b L1 pL1 ob
  have w2 := h.weight_a L2 pL2 oa
  have w3 := h.weight_b R1 pR1 ob.rev
  have w4 := h.weight_a R2 pR2 oa.rev
  -- the sizes of the groups
  have e := sqd_small h.ga_lt (b := a) (by omega)
  have f := sqd_le (gb_lt sb) hn
  have hAB : 12 * ((sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n))) ≤ a * excess (gb sb) b * (a * excess (gb sb) b) + b * excess (ga sa) a * (b * excess (ga sa) a) := by
    have d1 : 0 ≤ (3 * b - n : Int) ∧ (3 * b - n : Int) ≤ 2 := by omega
    generalize excess (ga sa) a = X at *
    generalize excess (gb sb) b = Y at *
    generalize (3 * b - n : Int) = d' at *
    have t2 : (Y + d') * (Y + d') ≤ 2 * (Y * Y) + 8 := by
      have := mul_self_nonneg (Y - d')
      have := Int.mul_nonneg (by omega : 0 ≤ 2 - d') (by omega : 0 ≤ 2 + d'); grind
    have xx := mul_self_nonneg X
    have yy := mul_self_nonneg Y
    have g1 : (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - d') ≤ 12 * (X * X) * (3 * (2 * (Y * Y) + 8)) := Int.mul_le_mul (by omega) (by omega) f.1 (by omega)
    have g2 : 100 * Y * (100 * Y) ≤ (b : Int) * b := Int.mul_le_mul y.2 y.2 (by omega) (by omega)
    have g3 := Int.mul_le_mul_of_nonneg_left g2 xx
    have g6 : (1000 : Int) * 1000 ≤ (b : Int) * b := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have g7 := Int.mul_le_mul_of_nonneg_right g6 xx
    have g8 := Int.mul_nonneg xx yy
    have g9 := mul_self_nonneg (a * Y)
    grind
  -- groups that are too large
  have two : ∀ F : Int, 0 ≤ F → 2 * (3 * (F * F)) ≤ 3 * (2 * (F * (F + 1))) := by intro F hF; grind
  have G1 : 2 * ((b : Int) * excess (ga sa) a * (b * excess (ga sa) a)) ≤ 9 * su fun v => su fun w => bi (LB D sb v w) * (2 * (pos (dev (ga sa) a (pl (gb sb v) 1)) * (pos (dev (ga sa) a (pl (gb sb v) 1)) + 1))) := by
    have k1 := h.gain_b hL' (by omega)
    have k2 : 2 * (su fun v => su fun w => bi (LB D sb v w) * (3 * (pos (dev (ga sa) a (pl (gb sb v) 1)) * pos (dev (ga sa) a (pl (gb sb v) 1))))) ≤
        3 * su fun v => su fun w => bi (LB D sb v w) * (2 * (pos (dev (ga sa) a (pl (gb sb v) 1)) * (pos (dev (ga sa) a (pl (gb sb v) 1)) + 1))) := by
      rw [← su_smul, ← su_smul]
      refine su_le fun v => ?_
      rw [← su_smul, ← su_smul]
      refine su_le fun w => ?_
      rw [Int.mul_left_comm 2, Int.mul_left_comm 3 (bi _)]
      exact bi_mul_le fun _ => two _ (pos_nonneg _)
    omega
  have G2 : 2 * ((a : Int) * excess (gb sb) b * (a * excess (gb sb) b)) ≤ 9 * su fun s => su fun t => bi (LA D sa s t) * (2 * (pos (dev (gb sb) b (pl (ga sa s) 2)) * (pos (dev (gb sb) b (pl (ga sa s) 2)) + 1))) := by
    have k1 := h.gain_a hL' (by omega)
    have k2 : 2 * (su fun s => su fun t => bi (LA D sa s t) * (3 * (pos (dev (gb sb) b (pl (ga sa s) 2)) * pos (dev (gb sb) b (pl (ga sa s) 2))))) ≤
        3 * su fun s => su fun t => bi (LA D sa s t) * (2 * (pos (dev (gb sb) b (pl (ga sa s) 2)) * (pos (dev (gb sb) b (pl (ga sa s) 2)) + 1))) := by
      rw [← su_smul, ← su_smul]
      refine su_le fun v => ?_
      rw [← su_smul, ← su_smul]
      refine su_le fun w => ?_
      rw [Int.mul_left_comm 2, Int.mul_left_comm 3 (bi _)]
      exact bi_mul_le fun _ => two _ (pos_nonneg _)
    omega
  refine final_exact (L := L) (Z := ct L0 + ct R0) (N := ct L1 + ct L2 + (ct R1 + ct R2)) (u := a * excess (gb sb) b) (v := b * excess (ga sa) a) (by omega) c1 h.words_b_exact h.words_a_exact ?_ c5 (by omega) rfl
    (by have := ct_nonneg L1; have := ct_nonneg L2; have := ct_nonneg R1; have := ct_nonneg R2; omega) w1 w2 w3 w4 (pairs_eq ob (gb_lt sb)) (pairs_eq oa h.ga_lt) hAB G1 G2
  unfold lossFull at vL vR
  refine Int.le_trans ?_ c2
  omega
end
end BookCrossing.Stable
