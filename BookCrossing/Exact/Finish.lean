import BookCrossing.Exact.Edge
/-!
# At most two special wrong edges

If all wrong edges between opposite groups are expensive, except for at most one edge of each type at the two ends of one group, we get a sharp lower bound for the number of crossings.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {n m : Nat}
/-- the wrong edges of one type: some special ones, and the other ones with a larger value -/
theorem split_two (O S : Fin n → Fin m → Bool) (V : Fin n → Fin m → Int) (V0 δ : Int) (h : ∀ q p, O q p = true → (S q p = true ∧ V0 ≤ V q p) ∨ δ ≤ V q p) :
    ∃ O0 O1 : Fin n → Fin m → Bool, (∀ q p, bi (O q p) = bi (O0 q p) + bi (O1 q p)) ∧ (∀ q p, O0 q p = true → O q p = true ∧ S q p = true ∧ V0 ≤ V q p) ∧
      V0 * ct O0 + δ * ct O1 ≤ su fun q => su fun p => bi (O q p) * V q p := by
  refine ⟨fun q p => O q p && (S q p && decide (V0 ≤ V q p)), fun q p => O q p && !(S q p && decide (V0 ≤ V q p)), fun q p => ?_, fun q p r => ?_, ?_⟩
  · dsimp only
    cases O q p <;> cases (S q p && decide (V0 ≤ V q p)) <;> rfl
  · have r1 := Bool.and_eq_true_iff.1 r
    have r2 := Bool.and_eq_true_iff.1 r1.2
    exact ⟨r1.1, r2.1, of_decide_eq_true r2.2⟩
  · unfold ct
    rw [← su_smul V0, ← su_smul δ, ← su_add]
    refine su_le fun q => ?_
    rw [← su_smul V0, ← su_smul δ, ← su_add]
    refine su_le fun p => ?_
    have k := h q p
    dsimp only
    cases e : O q p
    · simp only [Bool.false_and, bi_false (p := false) rfl]; omega
    · have k := k e
      cases e1 : (S q p && decide (V0 ≤ V q p))
      · simp only [Bool.true_and, Bool.not_false, bi_false (p := false) rfl, bi_true (p := true) rfl]
        rcases k with k | k
        · rw [k.1, decide_eq_true k.2] at e1; exact Bool.noConfusion e1
        · omega
      · have g := of_decide_eq_true (Bool.and_eq_true_iff.1 e1).2
        simp only [Bool.true_and, Bool.not_true, bi_false (p := false) rfl, bi_true (p := true) rfl]; omega
end

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}

/-- **The final step.** `V0` is the value of the special edges, all other wrong edges have at least the value `δ`. If there is a special edge at the left end of `B_j`, something is left over (`S`). -/
theorem Close.finish (h : Close L a b D sb sa) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2)
    (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0) {C V0 δ S g : Int} (hM : MM D sb sa ≤ C) (hI : ∀ q p, IV D sb sa q p = false)
    (h0 : (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) = 0) {j : Nat}
    (eL : ∀ q p, OL (gb sb) (ga sa) (off D sb sa) q p = true → ((lf (LB D sb) q = 0 ∧ lf (LA D sa) p = 0 ∧ gb sb q = j) ∧ V0 ≤ GL a b D sb sa q p) ∨ δ ≤ GL a b D sb sa q p)
    (eR : ∀ q p, OR (gb sb) (ga sa) (off D sb sa) q p = true → ((rg (LB D sb) q = 0 ∧ rg (LA D sa) p = 0 ∧ gb sb q = pl j 2) ∧ V0 ≤ GR a b D sb sa q p) ∨ δ ≤ GR a b D sb sa q p)
    (cL : ∀ q p, OL (gb sb) (ga sa) (off D sb sa) q p = true → lf (LB D sb) q = 0 → lf (LA D sa) p = 0 → gb sb q = j → 4 * S ≤ slack a b D sb sa)
    (hC : KC C ≤ 4 * δ) (hg : 0 ≤ g) (hg1 : -V0 ≤ g) (hg2 : -2 * V0 - S - 1 ≤ g) :
    tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D + 4 * g := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have M0 : 0 ≤ MM D sb sa := su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
  have K0 := KC_pos (Int.le_trans M0 hM)
  have sl := slack_nonneg (D := D) hX hY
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
  have p1 : ct L0 = 0 ∧ V0 * ct L0 = 0 ∨ ct L0 = 1 ∧ V0 * ct L0 = V0 ∧ 4 * S ≤ slack a b D sb sa := by
    rcases (by omega : ct L0 = 0 ∨ ct L0 = 1) with r | r
    · exact Or.inl ⟨r, by rw [r]; exact Int.mul_zero _⟩
    · obtain ⟨q, p, e⟩ := ct_exists (O := L0) (by omega)
      have k := sL q p e
      exact Or.inr ⟨r, by rw [r]; exact Int.mul_one _, cL q p k.1 k.2.1.1 k.2.1.2.1 k.2.1.2.2⟩
  have p2 : ct R0 = 0 ∧ V0 * ct R0 = 0 ∨ ct R0 = 1 ∧ V0 * ct R0 = V0 := by
    rcases (by omega : ct R0 = 0 ∨ ct R0 = 1) with r | r
    · exact Or.inl ⟨r, by rw [r]; exact Int.mul_zero _⟩
    · exact Or.inr ⟨r, by rw [r]; exact Int.mul_one _⟩
  by_cases gN : ct L1 + ct R1 = 0
  · -- only special edges
    have t := h.total_eq hI
    rw [h0, Int.add_zero] at t
    have only : ∀ {O O0 O1 : Fin n → Fin m → Bool}, (∀ q p, bi (O q p) = bi (O0 q p) + bi (O1 q p)) → ct O1 = 0 → ct O = ct O0 ∧ ∀ q p, O q p = true → O0 q p = true := fun {O O0 O1} e z => by
      refine ⟨?_, fun q p r => ?_⟩
      · have : ct O = ct O0 + ct O1 := by
          unfold ct
          rw [← su_add]; refine su_congr fun q => ?_
          rw [← su_add]; exact su_congr fun p => e q p
        omega
      · have k := e q p
        rw [bi_true r, bi_false (ct_zero z q p)] at k
        cases e : O0 q p
        · rw [bi_false e] at k; omega
        · rfl
    have oL := only bL (by omega)
    have oR := only bR (by omega)
    -- no errors
    have er : errors a b D sb sa ≤ 0 := by
      have r1 := over_one (R := LB D sb) (fun v => Int.le_trans (eb_ct (OL (gb sb) (ga sa) (off D sb sa)) v) (by omega)) fun w => pos_nonneg (lam (gb sb) (ga sa) (off D sb sa) w + dev (ga sa) a (pl (gb sb w) 1))
      have r2 := over_one (R := fun v w => LB D sb w v) (fun v => Int.le_trans (eb_ct (OR (gb sb) (ga sa) (off D sb sa)) v) (by omega)) fun v => pos_nonneg (rho (gb sb) (ga sa) (off D sb sa) v + dev (ga sa) a (pl (gb sb v) 1))
      have r3 := over_one (R := LA D sa) (fun v => Int.le_trans (ea_ct (OL (gb sb) (ga sa) (off D sb sa)) v) (by omega)) fun t => pos_nonneg (sig (gb sb) (ga sa) (off D sb sa) t + dev (gb sb) b (pl (ga sa t) 2))
      have r4 := over_one (R := fun s t => LA D sa t s) (fun v => Int.le_trans (ea_ct (OR (gb sb) (ga sa) (off D sb sa)) v) (by omega)) fun s => pos_nonneg (mu (gb sb) (ga sa) (off D sb sa) s + dev (gb sb) b (pl (ga sa s) 2))
      unfold errors; omega
    have ne2 : j ≠ pl j 2 := by
      show j ≠ (j + 2) % 3; omega
    have offL : ∀ q p, L0 q p = true → off D sb sa q p = 2 := fun q p r => beq_iff.1 (Bool.and_eq_true_iff.1 (sL q p r).1).2
    have offR : ∀ q p, R0 q p = true → off D sb sa q p = 1 := fun q p r => beq_iff.1 (Bool.and_eq_true_iff.1 (sR q p r).1).2
    have sp : ∀ q p, OP D sb sa q p = true → L0 q p = true ∨ R0 q p = true := fun q p r => by
      have k := op_types (D := D) (sb := sb) (sa := sa) q p
      rw [bi_true r] at k
      cases e : OL (gb sb) (ga sa) (off D sb sa) q p
      · cases e' : OR (gb sb) (ga sa) (off D sb sa) q p
        · rw [bi_false e, bi_false e'] at k; exact absurd k (by decide)
        · exact Or.inr (oR.2 q p e')
      · exact Or.inl (oL.2 q p e)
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
    have d1 : δ * ct L1 = 0 := by rw [(by omega : ct L1 = 0)]; exact Int.mul_zero _
    have d2 : δ * ct R1 = 0 := by rw [(by omega : ct R1 = 0)]; exact Int.mul_zero _
    rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2 <;> rw [p1.1, p2.1] at dp <;> omega
  · -- at least one other edge
    have t := h.total_few hm2 hn2 hX hY hM hI
    have k : δ ≤ δ * ct L1 + δ * ct R1 := by
      rw [← Int.mul_add]
      have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ ct L1 + ct R1) (by omega : 0 ≤ δ)
      omega
    rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2 <;> omega
end
end BookCrossing.Stable
