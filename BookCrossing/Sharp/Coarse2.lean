import BookCrossing.Sharp.Coarse
/-!
# The coarse structure of an optimal drawing: the sum of all terms
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {n m : Nat}
/-- as `split_class`, but the values of the edges near the corners are only bounded from below by `-B0` -/
theorem split_coarse (O S : Fin n → Fin m → Bool) (V : Fin n → Fin m → Int) (A : Fin n → Int) (B : Fin m → Int) (K B0 : Int)
    (h : ∀ q p, O q p = true → (S q p = true ∧ 0 ≤ V q p + B0) ∨ A q - K ≤ V q p ∨ B p - K ≤ V q p) :
    ∃ O0 O1 O2 : Fin n → Fin m → Bool, (∀ q p, bi (O q p) = bi (O0 q p) + bi (O1 q p) + bi (O2 q p)) ∧ (∀ q p, O0 q p = true → S q p = true) ∧
      ((su fun q => su fun p => bi (O1 q p) * A q) - K * ct O1) + ((su fun q => su fun p => bi (O2 q p) * B p) - K * ct O2) - B0 * ct O0 ≤ su fun q => su fun p => bi (O q p) * V q p := by
  refine ⟨fun q p => O q p && (S q p && decide (0 ≤ V q p + B0)), fun q p => O q p && (!(S q p && decide (0 ≤ V q p + B0)) && decide (A q - K ≤ V q p)),
    fun q p => O q p && (!(S q p && decide (0 ≤ V q p + B0)) && !decide (A q - K ≤ V q p)), fun q p => ?_, fun q p r => ?_, ?_⟩
  · dsimp only
    cases O q p <;> cases (S q p && decide (0 ≤ V q p + B0)) <;> cases decide (A q - K ≤ V q p) <;> rfl
  · exact (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 r).2).1
  · unfold ct
    rw [← su_smul K, ← su_smul K, ← su_smul B0, ← su_sub, ← su_sub, ← su_add, ← su_sub]
    refine su_le fun q => ?_
    rw [← su_smul K, ← su_smul K, ← su_smul B0, ← su_sub, ← su_sub, ← su_add, ← su_sub]
    refine su_le fun p => ?_
    have k := h q p
    dsimp only
    cases e : O q p
    · simp only [Bool.false_and, bi_false (p := false) rfl]; omega
    · have k := k e
      cases e1 : (S q p && decide (0 ≤ V q p + B0))
      · by_cases g : A q - K ≤ V q p
        · rw [decide_eq_true g]
          simp only [Bool.true_and, Bool.not_false, Bool.not_true, bi_false (p := false) rfl, bi_true (p := true) rfl]; omega
        · rw [decide_eq_false g]
          simp only [Bool.true_and, Bool.not_false, bi_false (p := false) rfl, bi_true (p := true) rfl]
          rcases k with k | k | k
          · rw [k.1, decide_eq_true k.2] at e1; exact Bool.noConfusion e1
          · omega
          · omega
      · have g := of_decide_eq_true (Bool.and_eq_true_iff.1 e1).2
        simp only [Bool.true_and, Bool.not_true, Bool.false_and, bi_false (p := false) rfl, bi_true (p := true) rfl]; omega
end

/-- the numbers for the coarse structure; `u = a Y`, `v = b X`, `M0` is the number of edges near the corners, `T` belongs to the pairs in the wrong order -/
theorem coarse_final {L c nb na pb pa SB SA Q NX M0 N N1 N2 N3 N4 W1 W2 W3 W4 A1 A2 e2 h2 u v Ta Tb T s : Int} (hL : 1000000 ≤ L)
    (h1 : 2 * SB + 2 * SA + 4 * Q ≤ 4 * c + 4 * (nb * na) + 4 * NX) (h2' : nb * (2 * Ta) + pb ≤ 2 * SB) (h3 : na * (2 * Tb) + pa ≤ 2 * SA)
    (h4 : A1 + A2 + ((W1 - 20 * (u + v) * N1) + (W2 - 20 * (u + v) * N2)) + ((W3 - 20 * (u + v) * N3) + (W4 - 20 * (u + v) * N4)) - (5 * s + 20 * (u + v)) * M0 + 4 * T ≤ pb + pa + 4 * Q)
    (h5 : NX ≤ (M0 + N) * (M0 + N)) (hM0 : 0 ≤ M0) (hM1 : M0 ≤ 30258) (hs : 0 ≤ s) (hN : N = N1 + N2 + (N3 + N4))
    (w1 : L * (N1 * N1) ≤ 6 * W1) (w2 : L * (N2 * N2) ≤ 6 * W2) (w3 : L * (N3 * N3) ≤ 6 * W3) (w4 : L * (N4 * N4) ≤ 6 * W4) (h8 : 2 * nb = Tb + h2) (h9 : 2 * na = Ta + e2)
    (hAB : 12 * (e2 * h2) ≤ u * u + v * v + 12 * 576) (g1 : 2 * (v * v) ≤ 9 * A1) (g2 : 2 * (u * u) ≤ 9 * A2) (hc : 4 * c ≤ Ta * Tb) :
    u * u + v * v + 9 * (W1 + W2 + W3 + W4) + 72 * T ≤ 18 * (151290 * s) + 100000000000000 := by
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
  have m7 : M0 * M0 ≤ 30258 * 30258 := Int.mul_le_mul hM1 hM1 hM0 (by omega)
  -- pairs of wrong edges
  have n1 : NX ≤ 2 * (M0 * M0) + 2 * (N * N) := by
    have := mul_self_nonneg (M0 - N); grind
  -- the loss
  have q1 : 20 * (u * N) * 24 ≤ u * u + 57600 * (N * N) := by
    have := mul_self_nonneg (u - 240 * N); grind
  have q2 : 20 * (v * N) * 24 ≤ v * v + 57600 * (N * N) := by
    have := mul_self_nonneg (v - 240 * N); grind
  have q1' : 20 * (u * M0) * 24 ≤ u * u + 57600 * (M0 * M0) := by
    have := mul_self_nonneg (u - 240 * M0); grind
  have q2' : 20 * (v * M0) * 24 ≤ v * v + 57600 * (M0 * M0) := by
    have := mul_self_nonneg (v - 240 * M0); grind
  have q3 : 20 * (u + v) * N1 + 20 * (u + v) * N2 + (20 * (u + v) * N3 + 20 * (u + v) * N4) = 20 * (u * N) + 20 * (v * N) := by rw [hN]; grind
  have q3' : (5 * s + 20 * (u + v)) * M0 = 5 * (s * M0) + 20 * (u * M0) + 20 * (v * M0) := by grind
  have q0 : s * M0 ≤ 30258 * s := by have := Int.mul_le_mul_of_nonneg_left hM1 hs; omega
  have q4 := mul_self_nonneg u
  have q5 := mul_self_nonneg v
  have q6 := mul_self_nonneg N
  -- the main terms
  have r1 : nb * (2 * Ta) = 2 * nb * Ta := by grind
  have r2 : na * (2 * Tb) = 2 * na * Tb := by grind
  have r3 : 4 * (nb * na) = 2 * nb * (2 * na) := by grind
  rw [r1, h8] at h2'
  rw [r2, h9] at h3
  rw [r3, h8, h9] at h1
  have r4 : (Tb + h2) * Ta + (Ta + e2) * Tb - (Tb + h2) * (Ta + e2) = Ta * Tb - e2 * h2 := by grind
  have r5 : pb + pa + 4 * Q ≤ e2 * h2 + 4 * NX := by omega
  clear r1 r2 r3 r4 h1 h2' h3 h8 h9 hc w1 w2 w3 w4 m1 m2 m3 m4 m5
  rw [q3'] at h4
  omega

section
variable {n m : Nat}
/-- one summand -/
theorem su_ge {F : Fin n → Int} (h : ∀ i, 0 ≤ F i) (i : Fin n) : F i ≤ su F := by
  rw [← su_eq i F]
  refine su_le fun j => ?_
  have := Int.mul_le_mul_of_nonneg_right (bi_01 (decide (i = j))).2 (h j)
  omega
theorem su_ge2 {F : Fin n → Fin m → Int} (h : ∀ i j, 0 ≤ F i j) (i : Fin n) (j : Fin m) : F i j ≤ su fun i => su fun j => F i j :=
  Int.le_trans (su_ge (h i) j) (su_ge (F := fun i => su fun j => F i j) (fun i => su_nonneg (h i)) i)
/-- the weight of the edges -/
theorem weight_ge (O : Fin n → Fin m → Bool) (A : Fin n → Fin m → Int) (s : Int) (h : ∀ q p, s ≤ 4 * A q p) : s * ct O ≤ 4 * su fun q => su fun p => bi (O q p) * A q p := by
  unfold ct
  rw [← su_smul, ← su_smul]
  refine su_le fun q => ?_
  rw [← su_smul, ← su_smul]
  refine su_le fun p => ?_
  rw [Int.mul_left_comm, Int.mul_comm]
  exact bi_mul_le fun _ => h q p
end

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
theorem NearAny.squares (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 2) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (ha : 1000 ≤ a) (hb : 1000 ≤ b) :
    12 * ((sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n))) ≤ a * excess (gb sb) b * (a * excess (gb sb) b) + b * excess (ga sa) a * (b * excess (ga sa) a) + 12 * 576 := by
  have x := h.up_a hL
  have y := h.up_b hL
  have e := sqd_le h.ga_lt hm
  have f := sqd_le (gb_lt sb) hn
  have d0 : 0 ≤ (3 * a - m : Int) ∧ (3 * a - m : Int) ≤ 2 := by omega
  have d1 : 0 ≤ (3 * b - n : Int) ∧ (3 * b - n : Int) ≤ 2 := by omega
  generalize excess (ga sa) a = X at *
  generalize excess (gb sb) b = Y at *
  generalize (3 * a - m : Int) = d at *
  generalize (3 * b - n : Int) = d' at *
  have t1 : (X + d) * (X + d) ≤ 2 * (X * X) + 8 := by
    have := mul_self_nonneg (X - d)
    have := Int.mul_nonneg (by omega : 0 ≤ 2 - d) (by omega : 0 ≤ 2 + d); grind
  have t2 : (Y + d') * (Y + d') ≤ 2 * (Y * Y) + 8 := by
    have := mul_self_nonneg (Y - d')
    have := Int.mul_nonneg (by omega : 0 ≤ 2 - d') (by omega : 0 ≤ 2 + d'); grind
  have xx := mul_self_nonneg X
  have yy := mul_self_nonneg Y
  have g1 : (sqd (ga sa) a - d) * (sqd (gb sb) b - d') ≤ 3 * (2 * (X * X) + 8) * (3 * (2 * (Y * Y) + 8)) := Int.mul_le_mul (by omega) (by omega) f.1 (by omega)
  have g2 : 100 * Y * (100 * Y) ≤ (b : Int) * b := Int.mul_le_mul y.2 y.2 (by omega) (by omega)
  have g3 := Int.mul_le_mul_of_nonneg_left g2 xx
  have g4 : (1000 : Int) * 1000 ≤ (a : Int) * a := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have g5 := Int.mul_le_mul_of_nonneg_right g4 yy
  have g6 : (1000 : Int) * 1000 ≤ (b : Int) * b := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have g7 := Int.mul_le_mul_of_nonneg_right g6 xx
  have g8 := Int.mul_nonneg xx yy
  grind
/-- groups that are too large -/
theorem NearAny.large_a (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (hb : 100 ≤ b) :
    2 * ((b : Int) * excess (ga sa) a * (b * excess (ga sa) a)) ≤ 9 * su fun v => su fun w => bi (LB D sb v w) * (2 * (pos (dev (ga sa) a (pl (gb sb v) 1)) * (pos (dev (ga sa) a (pl (gb sb v) 1)) + 1))) := by
  have two : ∀ F : Int, 0 ≤ F → 2 * (3 * (F * F)) ≤ 3 * (2 * (F * (F + 1))) := by intro F hF; grind
  have k1 := h.gain_b hL hb
  have k2 : 2 * (su fun v => su fun w => bi (LB D sb v w) * (3 * (pos (dev (ga sa) a (pl (gb sb v) 1)) * pos (dev (ga sa) a (pl (gb sb v) 1))))) ≤
      3 * su fun v => su fun w => bi (LB D sb v w) * (2 * (pos (dev (ga sa) a (pl (gb sb v) 1)) * (pos (dev (ga sa) a (pl (gb sb v) 1)) + 1))) := by
    rw [← su_smul, ← su_smul]
    refine su_le fun v => ?_
    rw [← su_smul, ← su_smul]
    refine su_le fun w => ?_
    rw [Int.mul_left_comm 2, Int.mul_left_comm 3 (bi _)]
    exact bi_mul_le fun _ => two _ (pos_nonneg _)
  omega
theorem NearAny.large_b (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (ha : 100 ≤ a) :
    2 * ((a : Int) * excess (gb sb) b * (a * excess (gb sb) b)) ≤ 9 * su fun s => su fun t => bi (LA D sa s t) * (2 * (pos (dev (gb sb) b (pl (ga sa s) 2)) * (pos (dev (gb sb) b (pl (ga sa s) 2)) + 1))) := by
  have two : ∀ F : Int, 0 ≤ F → 2 * (3 * (F * F)) ≤ 3 * (2 * (F * (F + 1))) := by intro F hF; grind
  have k1 := h.gain_a hL ha
  have k2 : 2 * (su fun s => su fun t => bi (LA D sa s t) * (3 * (pos (dev (gb sb) b (pl (ga sa s) 2)) * pos (dev (gb sb) b (pl (ga sa s) 2))))) ≤
      3 * su fun s => su fun t => bi (LA D sa s t) * (2 * (pos (dev (gb sb) b (pl (ga sa s) 2)) * (pos (dev (gb sb) b (pl (ga sa s) 2)) + 1))) := by
    rw [← su_smul, ← su_smul]
    refine su_le fun v => ?_
    rw [← su_smul, ← su_smul]
    refine su_le fun w => ?_
    rw [Int.mul_left_comm 2, Int.mul_left_comm 3 (bi _)]
    exact bi_mul_le fun _ => two _ (pos_nonneg _)
  omega

/-- **The coarse structure of an optimal drawing.** -/
theorem NearAny.coarse (h : NearAny L a b D sb sa) (hL : 1000000 ≤ L) (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 2) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (hab : a ≤ 3 * b) (hba : b ≤ 3 * a)
    (ha : 1000000000 ≤ a) (hb : 1000000000 ≤ b) (hc : 4 * (crossings D : Int) ≤ tri a (3 * a - m) * tri b (3 * b - n))
    (hTV : ∀ q p, IV D sb sa q p = true → (a : Int) * b ≤ 2 * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p) :
    excess (ga sa) a = 0 ∧ excess (gb sb) b = 0 ∧ MM D sb sa ≤ 2000000 ∧ ∀ q p, IV D sb sa q p = false := by
  have hL' : 1000 ≤ L := by omega
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have x := h.up_a hL'
  have y := h.up_b hL'
  have c1 := collectX h.rb h.ra h.obb h.oaa h.oba h.oab
  have c2 := h.combine_inv
  have hd : 0 ≤ (a : Int) ∧ 0 ≤ (b : Int) := by omega
  -- the classes of wrong edges
  obtain ⟨L0, L1, L2, eL, sL, vL⟩ := split_coarse (OL (gb sb) (ga sa) (off D sb sa)) (fun q p => decide (lf (LB D sb) q ≤ 20 ∧ lf (LA D sa) p ≤ 20)) (VL a b D sb sa)
    (fun q => a * (lf (LB D sb) q + 1)) (fun p => b * (lf (LA D sa) p + 1)) (lossFull a b sb sa) (5 * (a + b) + lossFull a b sb sa) fun q p r =>
      (coarse_class (by omega) (by omega) (by omega) (by omega) (lf_nonneg q) (lf_nonneg p) (h.value_L hL' hm hn hm2 hn2 (by omega) (by omega) q p r)).imp (fun k => ⟨decide_eq_true k.1, by omega⟩) fun k => k
  obtain ⟨R0, R1, R2, eR, sR, vR⟩ := split_coarse (OR (gb sb) (ga sa) (off D sb sa)) (fun q p => decide (lf (fun x y => LB D sb y x) q ≤ 20 ∧ lf (fun x y => LA D sa y x) p ≤ 20)) (VR a b D sb sa)
    (fun q => a * (lf (fun x y => LB D sb y x) q + 1)) (fun p => b * (lf (fun x y => LA D sa y x) p + 1)) (lossFull a b sb sa) (5 * (a + b) + lossFull a b sb sa) fun q p r =>
      (coarse_class (by omega) (by omega) (by omega) (by omega) (rg_nonneg q) (rg_nonneg p) (h.value_R hL' hm hn hm2 hn2 (by omega) (by omega) q p r)).imp (fun k => ⟨decide_eq_true k.1, by omega⟩) fun k => k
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
  -- few edges near the corners
  have z1 : ct L0 ≤ 15129 := few_corner ob oa (gb_lt sb) h.ga_lt L0 fun q p r => of_decide_eq_true (sL q p r)
  have z2 : ct R0 ≤ 15129 := few_corner ob.rev oa.rev (gb_lt sb) h.ga_lt R0 fun q p r => of_decide_eq_true (sR q p r)
  -- the number of wrong edges
  have cM : MM D sb sa = ct L0 + ct R0 + (ct L1 + ct L2 + (ct R1 + ct R2)) := by
    have k : MM D sb sa = su fun q => su fun p => bi (L0 q p) + bi (R0 q p) + (bi (L1 q p) + bi (L2 q p) + (bi (R1 q p) + bi (R2 q p))) :=
      su_congr fun q => su_congr fun p => by have := op q p; have := eL q p; have := eR q p; omega
    rw [k]; unfold ct; simp only [su_add]
  have c5 : Q4 (fun v w s t => bi (DX D sb sa v s w t)) ≤ (ct L0 + ct R0 + (ct L1 + ct L2 + (ct R1 + ct R2))) * (ct L0 + ct R0 + (ct L1 + ct L2 + (ct R1 + ct R2))) := by
    rw [← cM]
    refine Int.le_trans ?_ (Int.le_of_eq (q4_pair fun v s => bi (OP D sb sa v s)))
    refine su_le fun v => su_le fun w => su_le fun s => su_le fun t => ?_
    show bi (DX D sb sa v s w t) ≤ bi (OP D sb sa v s) * bi (OP D sb sa w t)
    rw [← bi_and]
    exact bi_le fun r => by rw [(dx_op r).1, (dx_op r).2.1]; rfl
  -- the weights
  have w1 := h.weight_b L1 pL1 ob
  have w2 := h.weight_a L2 pL2 oa
  have w3 := h.weight_b R1 pR1 ob.rev
  have w4 := h.weight_a R2 pR2 oa.rev
  have n0 := ct_nonneg L0
  have n0' := ct_nonneg R0
  have n1 := ct_nonneg L1
  have n2 := ct_nonneg L2
  have n3 := ct_nonneg R1
  have n4 := ct_nonneg R2
  have res := coarse_final (L := L) (M0 := ct L0 + ct R0) (N := ct L1 + ct L2 + (ct R1 + ct R2)) (u := a * excess (gb sb) b) (v := b * excess (ga sa) a) (s := a + b)
    (T := su fun q => su fun p => bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p) (by omega) c1 h.words_b_exact h.words_a_exact
    (by
      unfold lossFull at vL vR
      refine Int.le_trans ?_ c2
      have e : (5 * ((a : Int) + b) + 20 * (a * excess (gb sb) b + b * excess (ga sa) a)) * (ct L0 + ct R0) = (5 * ((a : Int) + b) + 20 * (a * excess (gb sb) b + b * excess (ga sa) a)) * ct L0 + (5 * ((a : Int) + b) + 20 * (a * excess (gb sb) b + b * excess (ga sa) a)) * ct R0 := Int.mul_add _ _ _
      omega)
    c5 (by omega) (by omega) (by omega) rfl w1 w2 w3 w4 (pairs_eq ob (gb_lt sb)) (pairs_eq oa h.ga_lt) (h.squares hL' hm hm2 hn hn2 (by omega) (by omega)) (h.large_a hL' (by omega)) (h.large_b hL' (by omega)) hc
  -- lower bounds for the terms
  have r1 := weight_ge L1 (fun q p => a * (lf (LB D sb) q + 1)) (a + b) fun q p => by
    have := Int.mul_nonneg hd.1 (lf_nonneg (R := LB D sb) q); rw [Int.mul_add]; omega
  have r2 := weight_ge L2 (fun q p => b * (lf (LA D sa) p + 1)) (a + b) fun q p => by
    have := Int.mul_nonneg hd.2 (lf_nonneg (R := LA D sa) p); rw [Int.mul_add]; omega
  have r3 := weight_ge R1 (fun q p => a * (lf (fun x y => LB D sb y x) q + 1)) (a + b) fun q p => by
    have := Int.mul_nonneg hd.1 (lf_nonneg (R := fun x y => LB D sb y x) q); rw [Int.mul_add]; omega
  have r4 := weight_ge R2 (fun q p => b * (lf (fun x y => LA D sa y x) p + 1)) (a + b) fun q p => by
    have := Int.mul_nonneg hd.2 (lf_nonneg (R := fun x y => LA D sa y x) p); rw [Int.mul_add]; omega
  have ab0 := Int.mul_nonneg hd.1 hd.2
  have T0 : ∀ q p, 0 ≤ bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p := fun q p => bi_mul_nonneg fun r => by have := hTV q p r; omega
  have T1 := su_nonneg fun q => su_nonneg fun p => T0 q p
  have u2 := mul_self_nonneg (a * excess (gb sb) b)
  have v2 := mul_self_nonneg (b * excess (ga sa) a)
  have s0 : (0 : Int) ≤ a + b := by omega
  have W0 : 0 ≤ (a + b : Int) * ct L1 ∧ 0 ≤ (a + b : Int) * ct L2 ∧ 0 ≤ (a + b : Int) * ct R1 ∧ 0 ≤ (a + b : Int) * ct R2 := ⟨Int.mul_nonneg s0 n1, Int.mul_nonneg s0 n2, Int.mul_nonneg s0 n3, Int.mul_nonneg s0 n4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases (by omega : excess (ga sa) a = 0 ∨ 1 ≤ excess (ga sa) a) with g | g
    · exact g
    · exfalso
      have k1 := Int.mul_le_mul_of_nonneg_left g hd.2
      have k2 : (b : Int) * b ≤ b * excess (ga sa) a * (b * excess (ga sa) a) := Int.mul_le_mul (by omega) (by omega) hd.2 (by omega)
      have k3 : 1000000000 * (b : Int) ≤ b * b := Int.mul_le_mul_of_nonneg_right (by omega) hd.2
      omega
  · rcases (by omega : excess (gb sb) b = 0 ∨ 1 ≤ excess (gb sb) b) with g | g
    · exact g
    · exfalso
      have k1 := Int.mul_le_mul_of_nonneg_left g hd.1
      have k2 : (a : Int) * a ≤ a * excess (gb sb) b * (a * excess (gb sb) b) := Int.mul_le_mul (by omega) (by omega) hd.1 (by omega)
      have k3 : 1000000000 * (a : Int) ≤ a * a := Int.mul_le_mul_of_nonneg_right (by omega) hd.1
      omega
  · rw [cM]
    have k : (a + b : Int) * (ct L1 + ct L2 + (ct R1 + ct R2)) ≤ (a + b) * 1900000 := by
      rw [Int.mul_add, Int.mul_add, Int.mul_add]; omega
    have := Int.le_of_mul_le_mul_left k (by omega)
    omega
  · intro q p
    cases r : IV D sb sa q p
    · rfl
    · exfalso
      have k1 := su_ge2 T0 q p
      rw [r, bi_true (p := true) rfl, Int.one_mul] at k1
      have k2 := hTV q p r
      have k3 : 1000000000 * (a : Int) ≤ a * b := by rw [Int.mul_comm]; exact Int.mul_le_mul_of_nonneg_left (by omega) hd.1
      omega
end
end BookCrossing.Stable
