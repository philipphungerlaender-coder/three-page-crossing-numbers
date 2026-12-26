import BookCrossing.Sharp.Total
/-!
# At most two special wrong edges

If all wrong edges between opposite groups are expensive, except for at most two of them on the same page, we get a sharp lower bound for the number of crossings.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem dbB_true {jv is jw it f1 f4 : Nat} (h1 : dbS jv is f1 jw it f4 = true) (h2 : jv ≠ jw) (h3 : (f1 = 2 ∧ f4 = 1 ∧ jw = pl jv 2) ∨ (f1 = 1 ∧ f4 = 2 ∧ jv = pl jw 2)) : dbB jv is f1 jw it f4 = true := by
  unfold dbB dbX
  rw [h1, beq_ne h2]
  rcases h3 with ⟨rfl, rfl, r⟩ | ⟨rfl, rfl, r⟩
  · rw [show Nat.beq jw (pl jv 2) = true from beq_iff.2 r]; rfl
  · rw [show Nat.beq jv (pl jw 2) = true from beq_iff.2 r]
    cases Nat.beq jw (pl jv 2) <;> rfl

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
theorem dp_true {v w : Fin n} {s t : Fin m} (h1 : OP D sb sa v s = true) (h2 : OP D sb sa w t = true) (h : gb sb v ≠ gb sb w)
    (h3 : (off D sb sa v s = 2 ∧ off D sb sa w t = 1 ∧ gb sb w = pl (gb sb v) 2) ∨ (off D sb sa v s = 1 ∧ off D sb sa w t = 2 ∧ gb sb v = pl (gb sb w) 2)) : DP D sb sa v s w t = true := by
  unfold DP
  refine dbB_true ?_ h h3
  unfold OP at h1 h2; unfold dbS
  rw [h1, h2]; rfl

/-- the two values of an edge at the ends of its groups -/
theorem VL_corner {q : Fin n} {p : Fin m} (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0) (h1 : lf (LB D sb) q = 0) (h2 : lf (LA D sa) p = 0) : VL a b D sb sa q p = 4 * GL a b D sb sa q p := by
  have k1 := dev_neg hX (pl_lt (gb sb q) 1)
  have k2 := dev_neg hY (pl_lt (ga sa p) 2)
  unfold VL edgeVal GL gval
  dsimp only
  rw [h1, h2, pos_of_nonneg (by omega : 0 ≤ -dev (ga sa) a (pl (gb sb q) 1)), pos_of_nonneg (by omega : 0 ≤ -dev (gb sb) b (pl (ga sa p) 2)), Int.mul_zero, Int.mul_zero]
  omega
theorem VR_corner {q : Fin n} {p : Fin m} (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0) (h1 : rg (LB D sb) q = 0) (h2 : rg (LA D sa) p = 0) : VR a b D sb sa q p = 4 * GR a b D sb sa q p := by
  have k1 := dev_neg hX (pl_lt (gb sb q) 1)
  have k2 := dev_neg hY (pl_lt (ga sa p) 2)
  have h1' : lf (fun x y => LB D sb y x) q = 0 := h1
  have h2' : lf (fun x y => LA D sa y x) p = 0 := h2
  unfold VR edgeVal GR gval
  dsimp only
  rw [h1', h2', pos_of_nonneg (by omega : 0 ≤ -dev (ga sa) a (pl (gb sb q) 1)), pos_of_nonneg (by omega : 0 ≤ -dev (gb sb) b (pl (ga sa p) 2)), Int.mul_zero, Int.mul_zero]
  omega

theorem NearAny.finish (h : NearAny L a b D sb sa) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (hL : 1000 ≤ L) (ha : 1000 ≤ a) (hb : 1000 ≤ b)
    (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0) {C V0 δ g : Int} (hM : MM D sb sa ≤ C) (hI : ∀ q p, IV D sb sa q p = false)
    (h0 : (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) = 0) {j : Nat} (hj : j < 3)
    (eL : ∀ q p, OL (gb sb) (ga sa) (off D sb sa) q p = true → ((lf (LB D sb) q = 0 ∧ lf (LA D sa) p = 0 ∧ gb sb q = j) ∧ V0 ≤ GL a b D sb sa q p) ∨ δ ≤ GL a b D sb sa q p)
    (eR : ∀ q p, OR (gb sb) (ga sa) (off D sb sa) q p = true → ((rg (LB D sb) q = 0 ∧ rg (LA D sa) p = 0 ∧ gb sb q = pl j 2) ∧ V0 ≤ GR a b D sb sa q p) ∨ δ ≤ GR a b D sb sa q p)
    (hC : 24 * ((2 * C + 1) * (C * C)) + 4 * (C * C) + 8 ≤ 4 * δ) (hg : 0 ≤ g) (hg' : -2 * V0 - 1 ≤ g) :
    tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D + 4 * g := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have M0 : 0 ≤ MM D sb sa := su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
  have C0 := Int.mul_nonneg (by omega : 0 ≤ 2 * C + 1) (mul_self_nonneg C)
  have C1 := mul_self_nonneg C
  obtain ⟨L0, L1, bL, sL, vL⟩ := split_two (OL (gb sb) (ga sa) (off D sb sa)) (fun q p => decide (lf (LB D sb) q = 0 ∧ lf (LA D sa) p = 0 ∧ gb sb q = j)) (GL a b D sb sa) V0 δ fun q p r => (eL q p r).imp (fun k => ⟨decide_eq_true k.1, k.2⟩) fun k => k
  obtain ⟨R0, R1, bR, sR, vR⟩ := split_two (OR (gb sb) (ga sa) (off D sb sa)) (fun q p => decide (rg (LB D sb) q = 0 ∧ rg (LA D sa) p = 0 ∧ gb sb q = pl j 2)) (GR a b D sb sa) V0 δ fun q p r => (eR q p r).imp (fun k => ⟨decide_eq_true k.1, k.2⟩) fun k => k
  have sL := fun q p r => (sL q p r).imp_right fun k => k.imp_left fun k => of_decide_eq_true k
  have sR := fun q p r => (sR q p r).imp_right fun k => k.imp_left fun k => of_decide_eq_true k
  -- at most two special edges
  have z1 : ct L0 ≤ 1 := one_corner ob oa L0 j (pl j 1) fun q p r => ⟨(sL q p r).2.1.1, (sL q p r).2.1.2.1, (sL q p r).2.1.2.2, by rw [ol_iff (sL q p r).1, (sL q p r).2.1.2.2]⟩
  have z2 : ct R0 ≤ 1 := one_corner ob.rev oa.rev R0 (pl j 2) (pl (pl j 2) 1) fun q p r => ⟨(sR q p r).2.1.1, (sR q p r).2.1.2.1, (sR q p r).2.1.2.2, by rw [or_iff (sR q p r).1, (sR q p r).2.1.2.2]⟩
  have n0 := ct_nonneg L0
  have n0' := ct_nonneg R0
  have n1 := ct_nonneg L1
  have n1' := ct_nonneg R1
  have p1 : V0 * ct L0 = 0 ∨ V0 * ct L0 = V0 := by
    rcases (by omega : ct L0 = 0 ∨ ct L0 = 1) with r | r <;> rw [r]
    · left; omega
    · right; omega
  have p2 : V0 * ct R0 = 0 ∨ V0 * ct R0 = V0 := by
    rcases (by omega : ct R0 = 0 ∨ ct R0 = 1) with r | r <;> rw [r]
    · left; omega
    · right; omega
  by_cases gN : ct L1 + ct R1 = 0
  · -- only special edges
    have oL : ∀ q p, OL (gb sb) (ga sa) (off D sb sa) q p = true → L0 q p = true := fun q p r => by
      have k := bL q p
      rw [bi_true r, bi_false (ct_zero (by omega : ct L1 = 0) q p)] at k
      cases e : L0 q p
      · rw [bi_false e] at k; omega
      · rfl
    have oR : ∀ q p, OR (gb sb) (ga sa) (off D sb sa) q p = true → R0 q p = true := fun q p r => by
      have k := bR q p
      rw [bi_true r, bi_false (ct_zero (by omega : ct R1 = 0) q p)] at k
      cases e : R0 q p
      · rw [bi_false e] at k; omega
      · rfl
    have pp := pl_12 hj
    have ne2 : j ≠ pl j 2 := by
      show j ≠ (j + 2) % 3; omega
    have t := h.total_exact hm hn hL ha hb
    rw [h0, Int.add_zero] at t
    -- the values
    have uL : 4 * (V0 * ct L0) ≤ su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * VL a b D sb sa q p := by
      unfold ct
      rw [← su_smul V0, ← su_smul 4]
      refine su_le fun q => ?_
      rw [← su_smul V0, ← su_smul 4]
      refine su_le fun p => ?_
      cases r : OL (gb sb) (ga sa) (off D sb sa) q p
      · have k := bL q p
        rw [bi_false r] at k
        have := bi_nonneg (L0 q p)
        have := bi_nonneg (L1 q p)
        rw [(by omega : bi (L0 q p) = 0), bi_false (p := false) rfl, Int.zero_mul]; omega
      · have r0 := oL q p r
        have k := (sL q p r0).2
        rw [bi_true r0, VL_corner hX hY k.1.1 k.1.2.1, bi_true (p := true) rfl]; omega
    have uR : 4 * (V0 * ct R0) ≤ su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * VR a b D sb sa q p := by
      unfold ct
      rw [← su_smul V0, ← su_smul 4]
      refine su_le fun q => ?_
      rw [← su_smul V0, ← su_smul 4]
      refine su_le fun p => ?_
      cases r : OR (gb sb) (ga sa) (off D sb sa) q p
      · have k := bR q p
        rw [bi_false r] at k
        have := bi_nonneg (R0 q p)
        have := bi_nonneg (R1 q p)
        rw [(by omega : bi (R0 q p) = 0), bi_false (p := false) rfl, Int.zero_mul]; omega
      · have r0 := oR q p r
        have k := (sR q p r0).2
        rw [bi_true r0, VR_corner hX hY k.1.1 k.1.2.1, bi_true (p := true) rfl]; omega
    -- no correction terms
    have offL : ∀ q p, L0 q p = true → off D sb sa q p = 2 := fun q p r => beq_iff.1 (Bool.and_eq_true_iff.1 (sL q p r).1).2
    have offR : ∀ q p, R0 q p = true → off D sb sa q p = 1 := fun q p r => beq_iff.1 (Bool.and_eq_true_iff.1 (sR q p r).1).2
    have sp : ∀ q p, OP D sb sa q p = true → L0 q p = true ∨ R0 q p = true := fun q p r => by
      have k := op_types (D := D) (sb := sb) (sa := sa) q p
      rw [bi_true r] at k
      cases e : OL (gb sb) (ga sa) (off D sb sa) q p
      · cases e' : OR (gb sb) (ga sa) (off D sb sa) q p
        · rw [bi_false e, bi_false e'] at k; exact absurd k (by decide)
        · exact Or.inr (oR q p e')
      · exact Or.inl (oL q p e)
    have dx : Q4 (fun v w s t => bi (DX D sb sa v s w t)) = 0 := su_zero fun v => su_zero fun w => su_zero fun s => su_zero fun t => by
      refine bi_false (Bool.eq_false_iff.2 fun r => ?_)
      obtain ⟨r1, r2, r3, r4, r5⟩ := dx_op r
      rcases sp v s r1 with e1 | e1 <;> rcases sp w t r2 with e2 | e2
      · exact r3 ((sL v s e1).2.1.2.2.trans (sL w t e2).2.1.2.2.symm)
      · exact r4 ⟨offL v s e1, offR w t e2, by rw [(sL v s e1).2.1.2.2, (sR w t e2).2.1.2.2]⟩
      · exact r5 ⟨offR v s e1, offL w t e2, by rw [(sR v s e1).2.1.2.2, (sL w t e2).2.1.2.2]⟩
      · exact r3 ((sR v s e1).2.1.2.2.trans (sR w t e2).2.1.2.2.symm)
    -- the additional term for the two special edges
    have dp : 2 * (ct L0 * ct R0) ≤ Q4 fun v w s t => bi (DP D sb sa v s w t) := by
      have e : 2 * (ct L0 * ct R0) = Q4 fun v w s t => bi (L0 v s) * bi (R0 w t) + bi (R0 v s) * bi (L0 w t) := by
        rw [q4_mid]
        simp only [su_add, su_smul, su_smul']
        have := Int.mul_comm (ct L0) (ct R0)
        unfold ct at this ⊢
        omega
      rw [e]
      refine su_le fun v => su_le fun w => su_le fun s => su_le fun t => ?_
      show bi (L0 v s) * bi (R0 w t) + bi (R0 v s) * bi (L0 w t) ≤ bi (DP D sb sa v s w t)
      have q1 : L0 v s = true → R0 w t = true → DP D sb sa v s w t = true := fun e1 e2 =>
        dp_true (ol_op v s (sL v s e1).1) (or_op w t (sR w t e2).1) (by rw [(sL v s e1).2.1.2.2, (sR w t e2).2.1.2.2]; exact ne2) (Or.inl ⟨offL v s e1, offR w t e2, by rw [(sL v s e1).2.1.2.2, (sR w t e2).2.1.2.2]⟩)
      have q2 : R0 v s = true → L0 w t = true → DP D sb sa v s w t = true := fun e1 e2 =>
        dp_true (or_op v s (sR v s e1).1) (ol_op w t (sL w t e2).1) (by rw [(sR v s e1).2.1.2.2, (sL w t e2).2.1.2.2]; exact ne2.symm) (Or.inr ⟨offR v s e1, offL w t e2, by rw [(sR v s e1).2.1.2.2, (sL w t e2).2.1.2.2]⟩)
      have q3 : L0 v s = true → R0 v s = true → False := fun e1 e2 => ne2 ((sL v s e1).2.1.2.2.symm.trans (sR v s e2).2.1.2.2)
      have q4 := bi_nonneg (DP D sb sa v s w t)
      cases e1 : L0 v s <;> cases e2 : R0 w t <;> cases e3 : R0 v s <;> cases e4 : L0 w t <;> simp only [bi_false (p := false) rfl, bi_true (p := true) rfl] <;>
        first
        | omega
        | exact absurd (q3 e1 e3) not_false
        | (rw [q1 e1 e2]; decide)
        | (rw [q2 e3 e4]; decide)
    rw [dx] at t
    have p3 : ct L0 * ct R0 = 0 ∨ (ct L0 * ct R0 = 1 ∧ V0 * ct L0 = V0 ∧ V0 * ct R0 = V0) := by
      rcases (by omega : ct L0 = 0 ∨ ct L0 = 1) with r | r <;> rcases (by omega : ct R0 = 0 ∨ ct R0 = 1) with r' | r' <;> rw [r, r']
      · left; rfl
      · left; rfl
      · left; rfl
      · right; exact ⟨rfl, Int.mul_one _, Int.mul_one _⟩
    have p4 : ct L0 * ct R0 = 0 → V0 * ct L0 = 0 ∨ V0 * ct R0 = 0 := by
      intro k
      rcases (by omega : ct L0 = 0 ∨ ct L0 = 1) with r | r
      · left; rw [r]; omega
      · right; rw [r, Int.one_mul] at k; rw [k]; omega
    omega
  · -- at least one other edge
    have t := h.total_few hm2 hn2 hX hY hM hI
    have k : δ ≤ δ * ct L1 + δ * ct R1 := by
      rw [← Int.mul_add]
      have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ ct L1 + ct R1) (by omega : 0 ≤ δ)
      omega
    omega
end
end BookCrossing.Stable
