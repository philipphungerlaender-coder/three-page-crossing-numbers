import BookCrossing.Value.Edge
/-!
# The two special corners

If the group `c` of the first part has only `a - 2` vertices, there are two corners at which a wrong edge can lower the number of crossings: the right end of `B_c` (type `f = 1`) and the left end of `B_(c+1)` (type `f = 2`).
The two edges cross. All other wrong edges are too expensive.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-! ## At most one pair -/
theorem Ord.first {n : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool} (o : Ord J R) {q w : Fin n} (e : J q = J w) (h : lf R q = 0) (h' : lf R w = 0) : q = w := by
  have k : ∀ x y : Fin n, R x y = true → 1 ≤ lf R y := by
    intro x y r
    have h1 : (su fun z => bi (decide (x = z)) * bi (R z y)) ≤ lf R y := su_le fun z => by
      have := Int.mul_le_mul_of_nonneg_right (bi_01 (decide (x = z))).2 (bi_nonneg (R z y)); omega
    rw [su_eq x fun z => bi (R z y), bi_true r] at h1; exact h1
  rcases o.tot q w e with r | r | r
  · exact r
  · have := k _ _ r; omega
  · have := k _ _ r; omega
theorem one_pair {n m : Nat} (P : Fin n → Fin m → Bool) (h : ∀ q p q' p', P q p = true → P q' p' = true → q = q' ∧ p = p') : (su fun q => su fun p => bi (P q p)) ≤ 1 := by
  by_cases g : ∃ q p, P q p = true
  · obtain ⟨q, p, r⟩ := g
    have h1 : (su fun q' => su fun p' => bi (P q' p')) ≤ su fun q' => bi (decide (q = q')) * su fun p' => bi (decide (p = p')) := by
      refine su_le fun q' => ?_
      rw [← su_smul]
      refine su_le fun p' => ?_
      cases e : P q' p'
      · rw [bi_false rfl]; exact Int.mul_nonneg (bi_nonneg _) (bi_nonneg _)
      · obtain ⟨rfl, rfl⟩ := h _ _ _ _ r e
        rw [bi_true rfl, bi_true (decide_eq_true rfl), bi_true (decide_eq_true rfl)]; decide
    rw [su_eq1] at h1
    rw [su_smul', su_eq1] at h1
    omega
  · rw [su_zero fun q => su_zero fun p => bi_false (Bool.eq_false_iff.2 fun e => g ⟨q, p, e⟩)]; decide

section
variable {m n L a b : Nat} (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat)
/-- the wrong edge at the special corner, for the two types -/
def sR (c : Nat) (q : Fin n) (p : Fin m) : Bool := OR (gb sb) (ga sa) (off D sb sa) q p && (Nat.beq (gb sb q) c && decide (rg (LB D sb) q + rg (LA D sa) p = 0))
def sL (c : Nat) (q : Fin n) (p : Fin m) : Bool := OL (gb sb) (ga sa) (off D sb sa) q p && (Nat.beq (gb sb q) (pl c 1) && decide (lf (LB D sb) q + lf (LA D sa) p = 0))
/-- number of wrong edges at the special corners -/
def kR (c : Nat) : Int := su fun q => su fun p => bi (sR D sb sa c q p)
def kL (c : Nat) : Int := su fun q => su fun p => bi (sL D sb sa c q p)
variable {D sb sa}

theorem k_01 (ob : Ord (gb sb) (LB D sb)) (oa : Ord (ga sa) (LA D sa)) (c : Nat) : (kR D sb sa c = 0 ∨ kR D sb sa c = 1) ∧ (kL D sb sa c = 0 ∨ kL D sb sa c = 1) := by
  have h1 : 0 ≤ kR D sb sa c := su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
  have h2 : 0 ≤ kL D sb sa c := su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
  have h3 : kR D sb sa c ≤ 1 := one_pair _ fun q p q' p' r r' => by
    unfold sR at r r'
    rw [Bool.and_eq_true, Bool.and_eq_true] at r r'
    have e1 := beq_iff.1 r.2.1
    have e2 := beq_iff.1 r'.2.1
    have g1 := of_decide_eq_true r.2.2
    have g2 := of_decide_eq_true r'.2.2
    have i1 := or_iff r.1
    have i2 := or_iff r'.1
    have n1 := rg_nonneg (R := LB D sb) q
    have n2 := rg_nonneg (R := LA D sa) p
    have n3 := rg_nonneg (R := LB D sb) q'
    have n4 := rg_nonneg (R := LA D sa) p'
    exact ⟨ob.rev.first (by rw [e1, e2]) (show rg (LB D sb) q = 0 by omega) (show rg (LB D sb) q' = 0 by omega), oa.rev.first (by rw [i1, i2, e1, e2]) (show rg (LA D sa) p = 0 by omega) (show rg (LA D sa) p' = 0 by omega)⟩
  have h4 : kL D sb sa c ≤ 1 := one_pair _ fun q p q' p' r r' => by
    unfold sL at r r'
    rw [Bool.and_eq_true, Bool.and_eq_true] at r r'
    have e1 := beq_iff.1 r.2.1
    have e2 := beq_iff.1 r'.2.1
    have g1 := of_decide_eq_true r.2.2
    have g2 := of_decide_eq_true r'.2.2
    have i1 := ol_iff r.1
    have i2 := ol_iff r'.1
    have n1 := lf_nonneg (R := LB D sb) q
    have n2 := lf_nonneg (R := LA D sa) p
    have n3 := lf_nonneg (R := LB D sb) q'
    have n4 := lf_nonneg (R := LA D sa) p'
    exact ⟨ob.first (by rw [e1, e2]) (by omega) (by omega), oa.first (by rw [i1, i2, e1, e2]) (by omega) (by omega)⟩
  omega

/-! ## Pairs of wrong edges -/
theorem op_split (q : Fin n) (p : Fin m) : bi (OP D sb sa q p) = bi (OL (gb sb) (ga sa) (off D sb sa) q p) + bi (OR (gb sb) (ga sa) (off D sb sa) q p) := by
  unfold OP OL OR
  rw [bi_and, bi_and, bi_and, ← Int.mul_add]
  congr 1
  have := off_lt D sb sa q p
  rcases (by omega : off D sb sa q p = 0 ∨ off D sb sa q p = 1 ∨ off D sb sa q p = 2) with e | e | e <;> rw [e] <;> rfl
/-- a wrong edge that is not at a special corner -/
def tau (c : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (q : Fin n) (p : Fin m) : Int := bi (OP D sb sa q p) - bi (sR D sb sa c q p) - bi (sL D sb sa c q p)
theorem and_le (p q : Bool) : bi (p && q) ≤ bi p := bi_le fun h => (Bool.and_eq_true_iff.1 h).1
theorem tau_nonneg (c : Nat) (q : Fin n) (p : Fin m) : 0 ≤ tau c D sb sa q p := by
  have h1 : bi (sR D sb sa c q p) ≤ bi (OR (gb sb) (ga sa) (off D sb sa) q p) := and_le _ _
  have h2 : bi (sL D sb sa c q p) ≤ bi (OL (gb sb) (ga sa) (off D sb sa) q p) := and_le _ _
  unfold tau; rw [op_split]; omega

theorem kap_le (jq ip fq jw it fw : Nat) : kap jq ip fq jw it fw ≤ 2 * (bi (Nat.beq ip (pl jq 1) && !Nat.beq fq 0) * bi (Nat.beq it (pl jw 1) && !Nat.beq fw 0)) := by
  unfold kap dbS
  cases (Nat.beq ip (pl jq 1) && !Nat.beq fq 0) <;> cases (Nat.beq it (pl jw 1) && !Nat.beq fw 0) <;> cases (!Nat.beq jq jw) <;> cases good jq fq jw fw <;> decide
theorem kap_good {c : Nat} (hc : c < 3) (ip it : Nat) (h : Nat.beq ip (pl c 1) = true) (h' : Nat.beq it (pl (pl c 1) 1) = true) : kap c ip 1 (pl c 1) it 2 = -1 ∧ kap (pl c 1) it 2 c ip 1 = -1 := by
  unfold kap dbS
  rw [h, h']
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;> decide

theorem kp_arith {x y r l r' l' T1 T2 K : Int} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hr : r = 0 ∨ r = 1) (hl : l = 0 ∨ l = 1) (hr' : r' = 0 ∨ r' = 1) (hl' : l' = 0 ∨ l' = 1)
    (e1 : T1 = x - r - l) (e2 : T2 = y - r' - l') (h1 : 0 ≤ T1) (h2 : 0 ≤ T2) (hK : K ≤ 2 * (x * y)) (main : T1 = 0 → T2 = 0 → x = 1 → y = 1 → K ≤ -(r * l') - l * r') :
    K ≤ 3 * (T1 * y) + 3 * (x * T2) - r * l' - l * r' := by
  subst e1 e2
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hr with rfl | rfl <;> rcases hl with rfl | rfl <;> rcases hr' with rfl | rfl <;> rcases hl' with rfl | rfl <;> omega

theorem kp_tau {c : Nat} (hc : c < 3) (q : Fin n) (p : Fin m) (w : Fin n) (t : Fin m) :
    KP D sb sa q p w t ≤ 3 * (tau c D sb sa q p * bi (OP D sb sa w t)) + 3 * (bi (OP D sb sa q p) * tau c D sb sa w t) - bi (sR D sb sa c q p) * bi (sL D sb sa c w t) - bi (sL D sb sa c q p) * bi (sR D sb sa c w t) := by
  have t1 := tau_nonneg (D := D) (sb := sb) (sa := sa) c q p
  have t2 := tau_nonneg (D := D) (sb := sb) (sa := sa) c w t
  have k1 : KP D sb sa q p w t ≤ 2 * (bi (OP D sb sa q p) * bi (OP D sb sa w t)) := kap_le _ _ _ _ _ _
  have o1 := bi_01 (OP D sb sa q p)
  have o2 := bi_01 (OP D sb sa w t)
  have r1 := bi_01 (sR D sb sa c q p)
  have r2 := bi_01 (sR D sb sa c w t)
  have l1 := bi_01 (sL D sb sa c q p)
  have l2 := bi_01 (sL D sb sa c w t)
  -- both edges are at special corners
  have main : tau c D sb sa q p = 0 → tau c D sb sa w t = 0 → OP D sb sa q p = true → OP D sb sa w t = true → KP D sb sa q p w t ≤ - bi (sR D sb sa c q p) * bi (sL D sb sa c w t) - bi (sL D sb sa c q p) * bi (sR D sb sa c w t) := by
    intro z1 z2 g1 g2
    unfold tau at z1 z2
    rw [bi_true g1] at z1
    rw [bi_true g2] at z2
    have fR : ∀ x y, sR D sb sa c x y = true → gb sb x = c ∧ Nat.beq (ga sa y) (pl c 1) = true ∧ off D sb sa x y = 1 := by
      intro x y r
      unfold sR OR at r
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at r
      have e := beq_iff.1 r.2.1
      exact ⟨e, by rw [← e]; exact r.1.1, beq_iff.1 r.1.2⟩
    have fL : ∀ x y, sL D sb sa c x y = true → gb sb x = pl c 1 ∧ Nat.beq (ga sa y) (pl (pl c 1) 1) = true ∧ off D sb sa x y = 2 := by
      intro x y r
      unfold sL OL at r
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at r
      have e := beq_iff.1 r.2.1
      exact ⟨e, by rw [← e]; exact r.1.1, beq_iff.1 r.1.2⟩
    have ne : c ≠ pl c 1 := by rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;> decide
    cases a1 : sR D sb sa c q p <;> cases a2 : sL D sb sa c q p <;> rw [a1, a2] at z1
    · exact absurd z1 (by decide)
    · obtain ⟨j1, i1, f1⟩ := fL _ _ a2
      cases b1 : sR D sb sa c w t <;> cases b2 : sL D sb sa c w t <;> rw [b1, b2] at z2
      · exact absurd z2 (by decide)
      · obtain ⟨j2, i2, f2⟩ := fL _ _ b2
        unfold KP
        rw [j1, j2, kap_eq (pl_lt _ _)]; decide
      · obtain ⟨j2, i2, f2⟩ := fR _ _ b1
        unfold KP
        rw [j1, j2, f1, f2, (kap_good hc _ _ i2 i1).2]; decide
      · exact absurd z2 (by decide)
    · obtain ⟨j1, i1, f1⟩ := fR _ _ a1
      cases b1 : sR D sb sa c w t <;> cases b2 : sL D sb sa c w t <;> rw [b1, b2] at z2
      · exact absurd z2 (by decide)
      · obtain ⟨j2, i2, f2⟩ := fL _ _ b2
        unfold KP
        rw [j1, j2, f1, f2, (kap_good hc _ _ i1 i2).1]; decide
      · obtain ⟨j2, i2, f2⟩ := fR _ _ b1
        unfold KP
        rw [j1, j2, kap_eq hc]; decide
      · exact absurd z2 (by decide)
    · exact absurd z1 (by decide)
  exact kp_arith (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl t1 t2 k1 fun a1 a2 a3 a4 => by
    have b : ∀ x, bi x = 1 → x = true := by intro x; cases x <;> decide
    have := main a1 a2 (b _ a3) (b _ a4)
    rw [Int.neg_mul] at this; omega

/-- **The deductions for pairs of wrong edges.** -/
theorem sumK_le {c : Nat} (hc : c < 3) : sumK D sb sa ≤ 6 * ((MM D sb sa - kR D sb sa c - kL D sb sa c) * MM D sb sa) - 2 * (kR D sb sa c * kL D sb sa c) := by
  have t : (su fun q => su fun p => tau c D sb sa q p) = MM D sb sa - kR D sb sa c - kL D sb sa c := by
    unfold tau MM kR kL
    rw [← su_sub, ← su_sub]
    exact su_congr fun q => by rw [← su_sub, ← su_sub]
  have h : sumK D sb sa ≤ Q4 fun v w s t => 3 * (tau c D sb sa v s * bi (OP D sb sa w t)) + 3 * (bi (OP D sb sa v s) * tau c D sb sa w t) - bi (sR D sb sa c v s) * bi (sL D sb sa c w t) - bi (sL D sb sa c v s) * bi (sR D sb sa c w t) :=
    su_le fun v => su_le fun w => su_le fun s => su_le fun t => kp_tau hc v s w t
  have p : ∀ F G : Fin n → Fin m → Int, Q4 (fun v w s t => F v s * G w t) = (su fun v => su fun s => F v s) * su fun v => su fun s => G v s := by
    intro F G
    rw [q4_mid]
    simp only [su_smul, su_smul']
  rw [q4_sub, q4_sub, q4_add, q4_smul, q4_smul, p, p, p, p, t] at h
  show sumK D sb sa ≤ 6 * ((MM D sb sa - kR D sb sa c - kL D sb sa c) * MM D sb sa) - 2 * ((su fun q => su fun p => bi (sR D sb sa c q p)) * su fun q => su fun p => bi (sL D sb sa c q p))
  have e : (su fun v => su fun s => bi (OP D sb sa v s)) = MM D sb sa := rfl
  rw [e] at h
  grind
theorem sumK_le' : sumK D sb sa ≤ 2 * (MM D sb sa * MM D sb sa) := by
  have h : sumK D sb sa ≤ Q4 fun v w s t => 2 * (bi (OP D sb sa v s) * bi (OP D sb sa w t)) :=
    su_le fun v => su_le fun w => su_le fun s => su_le fun t => kap_le _ _ _ _ _ _
  rw [q4_smul, q4_pair fun v s => bi (OP D sb sa v s)] at h
  exact h
end
end BookCrossing.Stable
