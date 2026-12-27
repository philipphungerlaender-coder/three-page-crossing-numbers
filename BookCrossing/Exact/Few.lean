import BookCrossing.Exact.Value
import BookCrossing.Quad.Swap
/-!
# There are only few wrong edges

A drawing close to the construction with at most as many crossings has only a bounded number of wrong edges between opposite groups, no group that is too large, and no pair in the wrong order (`Few`).
This holds if the quotient of `m` and `n` is bounded, and also for all `n ≥ m` if at most one vertex is missing in the first part.
Without a condition for the quotient, we get a lower bound for the number of crossings with an error of the size `(m + n)³ / (m n)`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- What we know about a drawing with at most as many crossings as the construction: it is close to the construction, no group is too large, no pair is in the wrong order, and there are few wrong edges between opposite groups. -/
structure Few {m n : Nat} (C : Int) (L a b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Prop where
  near : Close L a b D sb sa
  hX : excess (ga sa) a = 0
  hY : excess (gb sb) b = 0
  hM : MM D sb sa ≤ C
  hI : ∀ q p, IV D sb sa q p = false

section
variable {n m : Nat}
/-- the wrong edges near the corners have at least the value `-B0`, and all others have the weight of one of their ends -/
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

/-- a bound for the number of wrong edges near the corners -/
def M1 (κ κ' : Int) : Int := 2 * (3 * (2 * (5 * κ) + 1) * (3 * (2 * (5 * κ') + 1)))
/-- the numbers for the coarse structure; `u = a Y`, `v = b X`, `M0` is the number of edges near the corners, `T` belongs to the pairs in the wrong order -/
theorem coarse_final {L c nb na pb pa SB SA Q NX M0 M N N1 N2 N3 N4 W1 W2 W3 W4 A1 A2 e2 h2 u v Ta Tb T s : Int} (hL : 1000000 ≤ L)
    (h1 : 2 * SB + 2 * SA + 4 * Q ≤ 4 * c + 4 * (nb * na) + 4 * NX) (h2' : nb * (2 * Ta) + pb ≤ 2 * SB) (h3 : na * (2 * Tb) + pa ≤ 2 * SA)
    (h4 : A1 + A2 + ((W1 - 20 * (u + v) * N1) + (W2 - 20 * (u + v) * N2)) + ((W3 - 20 * (u + v) * N3) + (W4 - 20 * (u + v) * N4)) - (5 * s + 20 * (u + v)) * M0 + 4 * T ≤ pb + pa + 4 * Q)
    (h5 : NX ≤ (M0 + N) * (M0 + N)) (hM0 : 0 ≤ M0) (hM1 : M0 ≤ M) (hs : 0 ≤ s) (hN : N = N1 + N2 + (N3 + N4))
    (w1 : L * (N1 * N1) ≤ 6 * W1) (w2 : L * (N2 * N2) ≤ 6 * W2) (w3 : L * (N3 * N3) ≤ 6 * W3) (w4 : L * (N4 * N4) ≤ 6 * W4) (h8 : 2 * nb = Tb + h2) (h9 : 2 * na = Ta + e2)
    (hAB : 12 * (e2 * h2) ≤ u * u + v * v + 12 * 576) (g1 : 2 * (v * v) ≤ 9 * A1) (g2 : 2 * (u * u) ≤ 9 * A2) :
    18 * (Ta * Tb) + (u * u + v * v) + 9 * (W1 + W2 + W3 + W4) + 72 * T ≤ 72 * c + 90 * (s * M) + 86544 * (M * M) + 10368 := by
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
  have m7 : M0 * M0 ≤ M * M := Int.mul_le_mul hM1 hM1 hM0 (by omega)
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
  have q0 : s * M0 ≤ s * M := Int.mul_le_mul_of_nonneg_left hM1 hs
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
  have r5 : Ta * Tb + (pb + pa + 4 * Q) ≤ 4 * c + e2 * h2 + 4 * NX := by omega
  clear r1 r2 r3 r4 h1 h2' h3 h8 h9 w1 w2 w3 w4 m1 m2 m3 m4 m5
  rw [q3'] at h4
  omega

section
variable {m n L a b : Nat} {C : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
theorem Close.squares (h : Close L a b D sb sa) (hL : 1000 ≤ L) (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 2) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (ha : 1000 ≤ a) (hb : 1000 ≤ b) :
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

/-- **The coarse structure.** All values of wrong edges between opposite groups are at least `-5 S`, and only a bounded number of them is negative. `W` is the weight of the other ones, and `T` belongs to the pairs in the wrong order. -/
theorem Close.coarse_sum (h : Close L a b D sb sa) (hL : 1000000 ≤ L) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) {δ S κ κ' : Int} (hδ : 0 ≤ δ ∧ δ ≤ 1) (hS : S = a + b * δ) (hm2 : (3 * a : Int) ≤ m + 1 + δ) (hn2 : 3 * b ≤ n + 2)
    (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') (hSa : S ≤ κ * a) (hSb : S ≤ κ' * b) (ha : 1000 ≤ a) (hb : 1000 ≤ b) {k : Int} (hk : κ ≤ k) (hk' : κ' ≤ k) : ∃ W T : Int, 0 ≤ W ∧ S * (MM D sb sa - M1 κ κ') ≤ k * W ∧ 0 ≤ T ∧ (∀ q p, IV D sb sa q p = true → (a : Int) * b ≤ 2 * T) ∧
      18 * (tri a (3 * a - m) * tri b (3 * b - n)) + (a * excess (gb sb) b * (a * excess (gb sb) b) + b * excess (ga sa) a * (b * excess (ga sa) a)) + 9 * W + 72 * T ≤
        72 * crossings D + 90 * (S * M1 κ κ') + 86544 * (M1 κ κ' * M1 κ κ') + 10368 := by
  have hL' : 1000 ≤ L := by omega
  have hSS : (a : Int) ≤ S := by have := Int.mul_nonneg (by omega : 0 ≤ (b : Int)) hδ.1; omega
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have x := h.up_a hL'
  have y := h.up_b hL'
  have c1 := collect_le h.rb h.ra h.obb h.oaa h.oba h.oab
  have c2 := h.combine_inv
  have hd : 0 ≤ (a : Int) ∧ 0 ≤ (b : Int) := by omega
  -- the classes of wrong edges
  obtain ⟨L0, L1, L2, eL, sL, vL⟩ := split_coarse (OL (gb sb) (ga sa) (off D sb sa)) (fun q p => decide (lf (LB D sb) q ≤ 5 * κ ∧ lf (LA D sa) p ≤ 5 * κ')) (VL a b D sb sa)
    (fun q => a * (lf (LB D sb) q + 1)) (fun p => b * (lf (LA D sa) p + 1)) (lossFull a b sb sa) (5 * S + lossFull a b sb sa) fun q p r =>
      (coarse_class (by omega) (by omega) hSa hSb (lf_nonneg q) (lf_nonneg p) (by rw [hS]; exact h.value_L hL' hm hn hδ hm2 hn2 (by omega) (by omega) q p r)).imp (fun k => ⟨decide_eq_true k.1, by omega⟩) fun k => k
  obtain ⟨R0, R1, R2, eR, sR, vR⟩ := split_coarse (OR (gb sb) (ga sa) (off D sb sa)) (fun q p => decide (lf (fun x y => LB D sb y x) q ≤ 5 * κ ∧ lf (fun x y => LA D sa y x) p ≤ 5 * κ')) (VR a b D sb sa)
    (fun q => a * (lf (fun x y => LB D sb y x) q + 1)) (fun p => b * (lf (fun x y => LA D sa y x) p + 1)) (lossFull a b sb sa) (5 * S + lossFull a b sb sa) fun q p r =>
      (coarse_class (by omega) (by omega) hSa hSb (rg_nonneg q) (rg_nonneg p) (by rw [hS]; exact h.value_R hL' hm hn hδ hm2 hn2 (by omega) (by omega) q p r)).imp (fun k => ⟨decide_eq_true k.1, by omega⟩) fun k => k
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
  have z1 := few_corner ob oa (gb_lt sb) h.ga_lt (by omega : 0 ≤ 5 * κ) (by omega : 0 ≤ 5 * κ') L0 fun q p r => of_decide_eq_true (sL q p r)
  have z2 := few_corner ob.rev oa.rev (gb_lt sb) h.ga_lt (by omega : 0 ≤ 5 * κ) (by omega : 0 ≤ 5 * κ') R0 fun q p r => of_decide_eq_true (sR q p r)
  -- the number of wrong edges
  have cM : MM D sb sa = ct L0 + ct R0 + (ct L1 + ct L2 + (ct R1 + ct R2)) := by
    have k : MM D sb sa = su fun q => su fun p => bi (L0 q p) + bi (R0 q p) + (bi (L1 q p) + bi (L2 q p) + (bi (R1 q p) + bi (R2 q p))) :=
      su_congr fun q => su_congr fun p => by have := op q p; have := eL q p; have := eR q p; omega
    rw [k]; unfold ct; simp only [su_add]
  have c5 : Q4 (fun v w s t => bi (DX D sb sa v s w t)) ≤ (ct L0 + ct R0 + (ct L1 + ct L2 + (ct R1 + ct R2))) * (ct L0 + ct R0 + (ct L1 + ct L2 + (ct R1 + ct R2))) := by
    rw [← cM]; exact dx_le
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
  have res := coarse_final (L := L) (M0 := ct L0 + ct R0) (N := ct L1 + ct L2 + (ct R1 + ct R2)) (u := a * excess (gb sb) b) (v := b * excess (ga sa) a) (s := S)
    (T := su fun q => su fun p => bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p) (by omega) c1 (words_b_le h.ga_lt ob a) (words_a_le h.ga_lt oa b)
    (by
      unfold lossFull at vL vR
      refine Int.le_trans ?_ c2
      have e : (5 * S + 20 * (a * excess (gb sb) b + b * excess (ga sa) a)) * (ct L0 + ct R0) = (5 * S + 20 * (a * excess (gb sb) b + b * excess (ga sa) a)) * ct L0 + (5 * S + 20 * (a * excess (gb sb) b + b * excess (ga sa) a)) * ct R0 := Int.mul_add _ _ _
      omega)
    (M := M1 κ κ') c5 (by omega) (by unfold M1; omega) (by omega) rfl w1 w2 w3 w4 (pairs_eq ob (gb_lt sb)) (pairs_eq oa h.ga_lt) (h.squares hL' hm (by omega) hn hn2 (by omega) (by omega)) (h.large_a hL' (by omega)) (h.large_b hL' (by omega))
  -- lower bounds for the terms
  have wa : ∀ x : Int, 0 ≤ x → S ≤ k * (a * (x + 1)) := fun x hx => by
    have k1 := Int.mul_le_mul_of_nonneg_right hk hd.1
    have k2 := Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ k) hd.1) hx
    grind
  have wb : ∀ x : Int, 0 ≤ x → S ≤ k * (b * (x + 1)) := fun x hx => by
    have k1 := Int.mul_le_mul_of_nonneg_right hk' hd.2
    have k2 := Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ k) hd.2) hx
    grind
  have r1 := weight_ge L1 (fun q p => a * (lf (LB D sb) q + 1)) S k fun q p => wa _ (lf_nonneg q)
  have r2 := weight_ge L2 (fun q p => b * (lf (LA D sa) p + 1)) S k fun q p => wb _ (lf_nonneg p)
  have r3 := weight_ge R1 (fun q p => a * (lf (fun x y => LB D sb y x) q + 1)) S k fun q p => wa _ (lf_nonneg q)
  have r4 := weight_ge R2 (fun q p => b * (lf (fun x y => LA D sa y x) p + 1)) S k fun q p => wb _ (lf_nonneg p)
  have ab0 := Int.mul_nonneg hd.1 hd.2
  have hTV := h.swap hm hn hL' (by omega) (by omega)
  have T0 : ∀ q p, 0 ≤ bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p := fun q p => bi_mul_nonneg fun r => by have := hTV q p r; omega
  have W0 : ∀ (O : Fin n → Fin m → Bool) (A : Fin n → Fin m → Int), (∀ q p, 0 ≤ A q p) → 0 ≤ su fun q => su fun p => bi (O q p) * A q p := fun O A hA => su_nonneg fun q => su_nonneg fun p => Int.mul_nonneg (bi_nonneg _) (hA q p)
  have wa0 : ∀ x : Int, 0 ≤ x → 0 ≤ (a : Int) * (x + 1) := fun x hx => Int.mul_nonneg hd.1 (by omega)
  have wb0 : ∀ x : Int, 0 ≤ x → 0 ≤ (b : Int) * (x + 1) := fun x hx => Int.mul_nonneg hd.2 (by omega)
  have s1 := W0 L1 (fun q p => a * (lf (LB D sb) q + 1)) fun q p => wa0 _ (lf_nonneg q)
  have s2 := W0 L2 (fun q p => b * (lf (LA D sa) p + 1)) fun q p => wb0 _ (lf_nonneg p)
  have s3 := W0 R1 (fun q p => a * (lf (fun x y => LB D sb y x) q + 1)) fun q p => wa0 _ (lf_nonneg q)
  have s4 := W0 R2 (fun q p => b * (lf (fun x y => LA D sa y x) p + 1)) fun q p => wb0 _ (lf_nonneg p)
  refine ⟨_, _, ?_, ?_, su_nonneg fun q => su_nonneg fun p => T0 q p, fun q p r => ?_, res⟩
  · omega
  · have e : ct L0 + ct R0 ≤ M1 κ κ' := by unfold M1; omega
    have e1 := Int.mul_le_mul_of_nonneg_left (by omega : MM D sb sa - M1 κ κ' ≤ ct L1 + ct L2 + (ct R1 + ct R2)) (by omega : 0 ≤ S)
    refine Int.le_trans e1 ?_
    rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    omega
  · have k1 := su_ge2 T0 q p
    rw [r, bi_true (p := true) rfl, Int.one_mul] at k1
    have := hTV q p r
    omega

/-- a bound for the number of all wrong edges between opposite groups -/
def CF (κ κ' k : Int) : Int := M1 κ κ' + k * (10 * M1 κ κ' + 1)
/-- **There are only few wrong edges** in a drawing with at most as many crossings as the construction. -/
theorem Close.coarse_core (h : Close L a b D sb sa) (hL : 1000000 ≤ L) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) {δ S κ κ' : Int} (hδ : 0 ≤ δ ∧ δ ≤ 1) (hS : S = a + b * δ) (hm2 : (3 * a : Int) ≤ m + 1 + δ) (hn2 : 3 * b ≤ n + 2)
    (hκ : 1 ≤ κ) (hκ' : 1 ≤ κ') (hSa : S ≤ κ * a) (hSb : S ≤ κ' * b) {k : Int} (hk : κ ≤ k) (hk' : κ' ≤ k) (ha : 200000 * (k * (M1 κ κ' * M1 κ κ')) ≤ a) (hb : 200000 * (k * (M1 κ κ' * M1 κ κ')) ≤ b)
    (hc : 4 * (crossings D : Int) ≤ tri a (3 * a - m) * tri b (3 * b - n)) : Few (CF κ κ' k) L a b D sb sa := by
  have hM : 1 ≤ M1 κ κ' := by
    unfold M1
    have := Int.mul_le_mul (by omega : 1 ≤ 3 * (2 * (5 * κ) + 1)) (by omega : 1 ≤ 3 * (2 * (5 * κ') + 1)) (by omega) (by omega)
    omega
  have m2 : M1 κ κ' ≤ M1 κ κ' * M1 κ κ' := by have := Int.mul_le_mul_of_nonneg_left hM (by omega : 0 ≤ M1 κ κ'); omega
  have m3 := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ k) (by omega : 0 ≤ M1 κ κ' * M1 κ κ')
  obtain ⟨W, T, W0, hW, T0, hT, res⟩ := h.coarse_sum hL hm hn hδ hS hm2 hn2 (by omega) (by omega) hSa hSb (by omega) (by omega) hk hk'
  have hd : 0 ≤ (a : Int) ∧ 0 ≤ (b : Int) := by omega
  have hSS : (a : Int) ≤ S := by have := Int.mul_nonneg hd.2 hδ.1; omega
  have u2 := mul_self_nonneg (a * excess (gb sb) b)
  have v2 := mul_self_nonneg (b * excess (ga sa) a)
  generalize hMM : M1 κ κ' = M at *
  -- the right side is smaller than `a²`, `b²` and `a b`
  have key : ∀ x y : Int, (x = a ∨ x = b) → (y = a ∨ y = b) → S ≤ k * y → 91 * (S * M) + 100000 * (M * M) ≤ x * y := fun x y hx hy hSy => by
    have k0 : 200000 * (k * (M * M)) ≤ x := by rcases hx with e | e <;> rw [e] <;> assumption
    have k0' : 200000 * (k * (M * M)) ≤ y := by rcases hy with e | e <;> rw [e] <;> assumption
    have k1 := Int.mul_le_mul_of_nonneg_right k0 (by omega : 0 ≤ y)
    have k2 := Int.mul_le_mul_of_nonneg_right hSy (by omega : 0 ≤ M)
    have k3 : k * y * M ≤ k * (M * M) * y := by
      have := Int.mul_le_mul_of_nonneg_left m2 (Int.mul_nonneg (by omega : 0 ≤ k) (by omega : 0 ≤ y)); grind
    have k4 : M * M ≤ k * (M * M) * y := by
      have := Int.mul_le_mul m3 (by omega : 1 ≤ y) (by omega) (by omega); omega
    have k5 : 200000 * (k * (M * M)) * y = 200000 * (k * (M * M) * y) := by grind
    omega
  have M2 := mul_self_nonneg M
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · rcases (by have := (h.up_a (by omega)).1; omega : excess (ga sa) a = 0 ∨ 1 ≤ excess (ga sa) a) with g | g
    · exact g
    · exfalso
      have k1 := Int.mul_le_mul_of_nonneg_left g hd.2
      have k2 : (b : Int) * b ≤ b * excess (ga sa) a * (b * excess (ga sa) a) := Int.mul_le_mul (by omega) (by omega) hd.2 (by omega)
      have k3 := key b b (Or.inr rfl) (Or.inr rfl) (Int.le_trans hSb (Int.mul_le_mul_of_nonneg_right hk' hd.2))
      omega
  · rcases (by have := (h.up_b (by omega)).1; omega : excess (gb sb) b = 0 ∨ 1 ≤ excess (gb sb) b) with g | g
    · exact g
    · exfalso
      have k1 := Int.mul_le_mul_of_nonneg_left g hd.1
      have k2 : (a : Int) * a ≤ a * excess (gb sb) b * (a * excess (gb sb) b) := Int.mul_le_mul (by omega) (by omega) hd.1 (by omega)
      have k3 := key a a (Or.inl rfl) (Or.inl rfl) (Int.le_trans hSa (Int.mul_le_mul_of_nonneg_right hk hd.1))
      omega
  · unfold CF
    rw [hMM]
    have k1 := Int.mul_le_mul_of_nonneg_left (by omega : 9 * W ≤ 90 * (S * M) + 86544 * (M * M) + 10368) (by omega : 0 ≤ k)
    have k2 : k * (86544 * (M * M) + 10368) ≤ k * (9 * S) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have k3 : S * (MM D sb sa - M) ≤ S * (k * (10 * M + 1)) := by grind
    have := Int.le_of_mul_le_mul_left k3 (by omega)
    omega
  · intro q p
    cases r : IV D sb sa q p
    · rfl
    · exfalso
      have k1 := hT q p r
      have k3 := key a b (Or.inl rfl) (Or.inr rfl) (Int.le_trans hSb (Int.mul_le_mul_of_nonneg_right hk' hd.2))
      omega
theorem Few.mono (h : Few C L a b D sb sa) {C' : Int} (hC : C ≤ C') : Few C' L a b D sb sa := ⟨h.near, h.hX, h.hY, Int.le_trans h.hM hC, h.hI⟩
/-- the case of a bounded quotient of `m` and `n` -/
theorem Close.coarse (h : Close L a b D sb sa) (hL : 1000000 ≤ L) (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 2) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (hab : a ≤ 3 * b) (hba : b ≤ 3 * a)
    (ha : 1000000000000000 ≤ a) (hb : 1000000000000000 ≤ b) (hc : 4 * (crossings D : Int) ≤ tri a (3 * a - m) * tri b (3 * b - n)) : Few 2000000 L a b D sb sa :=
  (h.coarse_core hL hm hn (δ := 1) (κ := 4) (κ' := 4) (k := 4) (by decide) rfl (by omega) hn2 (by decide) (by decide) (by omega) (by omega) (by decide) (by decide)
    (by show 200000 * (4 * ((30258 : Int) * 30258)) ≤ a; omega) (by show 200000 * (4 * ((30258 : Int) * 30258)) ≤ b; omega) hc).mono (by decide)
/-- the case that at most one vertex is missing in the first part -/
theorem Close.coarse_wide (h : Close L a b D sb sa) (hL : 1000000 ≤ L) (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 1) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (hab : a ≤ b)
    (ha : 1000000000000000 ≤ a) (hc : 4 * (crossings D : Int) ≤ tri a (3 * a - m) * tri b (3 * b - n)) : Few 2000000 L a b D sb sa :=
  (h.coarse_core hL hm hn (δ := 0) (κ := 4) (κ' := 4) (k := 4) (by decide) rfl (by omega) hn2 (by decide) (by decide) (by omega) (by omega) (by decide) (by decide)
    (by show 200000 * (4 * ((30258 : Int) * 30258)) ≤ a; omega) (by show 200000 * (4 * ((30258 : Int) * 30258)) ≤ b; omega) hc).mono (by decide)
end
end BookCrossing.Stable
