import BookCrossing.Wide.Corner
/-!
# The number of crossings in terms of the two corners

`Cor.star`: the number of crossings is at least the number for the special edges at the two corners, plus the part `SP` of the surplus that has not been used, minus the losses at the vertices of the first part.
All other wrong edges between opposite groups can be left out, because each of them has at least the value `b / 2`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- `10 ^ 24` -/
local notation "𝓔" => (1000000000000000000000000 : Int)

section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int} {p s : Fin m}
/-- the number of wrong edges with `f = 2` between the vertices after `p` in their group and the left neighbours -/
def NL (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (p : Fin m) : Int := su fun t => bi (LA D sa p t) * sig (gb sb) (ga sa) (off D sb sa) t
/-- the part of the surplus that is not used for the special edges -/
def SP (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (a b c : Nat) : Int :=
  SXB D sb sa a (pl c 2) + (SXA D sb sa b c + SXA D sb sa b (pl c 1) + SXA D sb sa b (pl c 2)) +
    4 * ((SQR D sb sa c + SQR D sb sa (pl c 1) + SQR D sb sa (pl c 2)) + (SQL D sb sa c + SQL D sb sa (pl c 1) + SQL D sb sa (pl c 2)))

theorem SP_nonneg : 0 ≤ SP D sb sa a b c := by
  have n0 := SXB_nonneg (D := D) (sb := sb) (sa := sa) a (pl c 2)
  have n2 := SXA_nonneg (D := D) (sb := sb) (sa := sa) b c
  have n3 := SXA_nonneg (D := D) (sb := sb) (sa := sa) b (pl c 1)
  have n4 := SXA_nonneg (D := D) (sb := sb) (sa := sa) b (pl c 2)
  have y1 := SQR_nonneg (D := D) (sb := sb) (sa := sa) c
  have y2 := SQR_nonneg (D := D) (sb := sb) (sa := sa) (pl c 1)
  have y3 := SQR_nonneg (D := D) (sb := sb) (sa := sa) (pl c 2)
  have y4 := SQL_nonneg (D := D) (sb := sb) (sa := sa) c
  have y5 := SQL_nonneg (D := D) (sb := sb) (sa := sa) (pl c 1)
  have y6 := SQL_nonneg (D := D) (sb := sb) (sa := sa) (pl c 2)
  unfold SP; omega
/-- the values of the other wrong edges between opposite groups -/
theorem Cor.other_ge (h : Cor R L a b D sb sa c μ τ β p s) {q : Fin n} {t : Fin m} (r : OF D sb sa p q t = true) : (b : Int) ≤ 2 * EL D sb sa q t := by
  have r := Bool.and_eq_true_iff.1 r
  have oa := ord_a (D := D) h.near.ra
  have k := h.drw.GL_wide r.1
  have k2 := h.drw.EL_low q t
  have z := h.drw.reg.sizes
  have ip := ol_iff r.1
  have ne : p ≠ t := fun e => by rw [decide_eq_true e] at r; exact Bool.noConfusion r.2
  have pp := pl_12 h.hc
  have jq := gb_lt sb q
  have hc := h.hc
  have e1 : pl c 1 = (c + 1) % 3 := rfl
  have e2 : pl c 2 = (c + 2) % 3 := rfl
  have l0 := lf_nonneg (R := LA D sa) t
  by_cases g : gb sb q = pl c 1
  · have lt : 1 ≤ lf (LA D sa) t := by
      rcases (by omega : lf (LA D sa) t = 0 ∨ 1 ≤ lf (LA D sa) t) with e | e
      · exact absurd (oa.first_unique h.lp (by rw [ip, g, pp.1, h.hp]) e).symm ne
      · exact e
    have m1 := Int.mul_le_mul_of_nonneg_left lt (by omega : 0 ≤ (b : Int))
    rw [g, pp.2.1, h.t0] at k
    omega
  · have d : dev (ga sa) a (pl (gb sb q) 2) = 0 := by
      have e3 : pl (gb sb q) 2 = (gb sb q + 2) % 3 := rfl
      rcases (by omega : pl (gb sb q) 2 = pl c 1 ∨ pl (gb sb q) 2 = pl c 2) with e | e
      · rw [e]; exact h.t1
      · rw [e]; exact h.t2
    have m1 := Int.mul_nonneg (by omega : 0 ≤ (b : Int)) l0
    rw [d] at k
    omega
/-- the special edges have different types and lie in different groups -/
theorem Cor.or_spec (h : Cor R L a b D sb sa c μ τ β p s) {q : Fin n} (r : OR (gb sb) (ga sa) (off D sb sa) q s = true) : gb sb q = c := by
  have ip := or_iff r
  have jq := gb_lt sb q
  have hc := h.hc
  rw [h.hs] at ip
  have e2 : pl (gb sb q) 1 = (gb sb q + 1) % 3 := rfl
  have e3 : pl c 1 = (c + 1) % 3 := rfl
  omega
/-- only pairs with another wrong edge need a correction term -/
theorem Cor.dx_le (h : Cor R L a b D sb sa c μ τ β p s) : Q4 (fun v w s t => bi (DX D sb sa v s w t)) ≤ 2 * ((ct (OF D sb sa p) + ct fun q t => OR (gb sb) (ga sa) (off D sb sa) q t && !decide (s = t)) * MM D sb sa) := by
  have pp := pl_12 h.hc
  obtain ⟨F, hF⟩ : ∃ F : Fin n → Fin m → Int, F = fun q t => bi (OF D sb sa p q t) + bi (OR (gb sb) (ga sa) (off D sb sa) q t && !decide (s = t)) := ⟨_, rfl⟩
  have F0 : ∀ q t, 0 ≤ F q t := fun q t => by rw [hF]; exact Int.add_nonneg (bi_nonneg _) (bi_nonneg _)
  have eF : ct (OF D sb sa p) + (ct fun q t => OR (gb sb) (ga sa) (off D sb sa) q t && !decide (s = t)) = su fun q => su fun t => F q t := by
    unfold ct; rw [← su_add, hF]; exact su_congr fun q => (su_add _ _).symm
  -- the types of the special edges
  have ty : ∀ q t, OP D sb sa q t = true → F q t = 0 → (off D sb sa q t = 2 ∧ gb sb q = pl c 1) ∨ (off D sb sa q t = 1 ∧ gb sb q = c) := fun q t r z => by
    have k := op_types (D := D) (sb := sb) (sa := sa) q t
    rw [r, bi_true (p := true) rfl] at k
    rw [hF] at z
    have z1 := bi_nonneg (OF D sb sa p q t)
    have z2 := bi_nonneg (OR (gb sb) (ga sa) (off D sb sa) q t && !decide (s = t))
    dsimp only at z
    cases r1 : OL (gb sb) (ga sa) (off D sb sa) q t
    · cases r2 : OR (gb sb) (ga sa) (off D sb sa) q t
      · rw [r1, r2] at k; exact absurd k (by decide)
      · rw [r2] at z2 z
        by_cases e : s = t
        · subst e; exact Or.inr ⟨beq_iff.1 (Bool.and_eq_true_iff.1 r2).2, h.or_spec r2⟩
        · rw [decide_eq_false e, show bi (true && !false) = 1 from rfl] at z; omega
    · by_cases e : p = t
      · subst e; exact Or.inl ⟨beq_iff.1 (Bool.and_eq_true_iff.1 r1).2, h.spec r1⟩
      · rw [show OF D sb sa p q t = true by unfold OF; rw [r1, decide_eq_false e]; rfl, bi_true (p := true) rfl] at z; omega
  have key : ∀ v w s t, bi (DX D sb sa v s w t) ≤ F v s * bi (OP D sb sa w t) + bi (OP D sb sa v s) * F w t := fun v w s t => by
    cases e : DX D sb sa v s w t
    · rw [bi_false (p := false) rfl]; exact Int.add_nonneg (Int.mul_nonneg (F0 _ _) (bi_nonneg _)) (Int.mul_nonneg (bi_nonneg _) (F0 _ _))
    · obtain ⟨o1, o2, o3, o4, o5⟩ := dx_op e
      rw [o1, o2, bi_true (p := true) rfl, Int.mul_one, Int.one_mul]
      rcases (by have := F0 v s; have := F0 w t; omega : 1 ≤ F v s + F w t ∨ (F v s = 0 ∧ F w t = 0)) with g | g
      · exact g
      · exfalso
        rcases ty v s o1 g.1 with x | x <;> rcases ty w t o2 g.2 with y | y
        · exact o3 (x.2.trans y.2.symm)
        · exact o4 ⟨x.1, y.1, by rw [x.2, y.2, pp.2.1]⟩
        · exact o5 ⟨x.1, y.1, by rw [x.2, y.2, pp.2.1]⟩
        · exact o3 (x.2.trans y.2.symm)
  refine Int.le_trans (su_le fun v => su_le fun w => su_le fun s => su_le fun t => key v w s t) ?_
  have e1 := q4_mid (F := fun (v w : Fin n) (s t : Fin m) => F v s * bi (OP D sb sa w t))
  have e2 := q4_mid (F := fun (v w : Fin n) (s t : Fin m) => bi (OP D sb sa v s) * F w t)
  have e3 : (su fun v => su fun s => su fun w => su fun t => F v s * bi (OP D sb sa w t)) = (su fun q => su fun t => F q t) * MM D sb sa := by
    unfold MM
    rw [← su_smul']; refine su_congr fun v => ?_
    rw [← su_smul']; refine su_congr fun s => ?_
    rw [← su_smul]; exact su_congr fun w => su_smul _ _
  have e4 : (su fun v => su fun s => su fun w => su fun t => bi (OP D sb sa v s) * F w t) = MM D sb sa * su fun q => su fun t => F q t := by
    unfold MM
    rw [← su_smul']; refine su_congr fun v => ?_
    rw [← su_smul']; refine su_congr fun s => ?_
    rw [← su_smul]; exact su_congr fun w => su_smul _ _
  have e5 : (su fun v => su fun w => su fun s => su fun t => F v s * bi (OP D sb sa w t) + bi (OP D sb sa v s) * F w t) =
      Q4 (fun (v w : Fin n) (s t : Fin m) => F v s * bi (OP D sb sa w t)) + Q4 fun (v w : Fin n) (s t : Fin m) => bi (OP D sb sa v s) * F w t := q4_add _ _
  rw [e5, e1, e2, e3, e4, eF, Int.mul_comm (MM D sb sa)]
  omega
/-- the special edges at the two corners cross each other -/
theorem Cor.dp_ge (h : Cor R L a b D sb sa c μ τ β p s) : 2 * (ct (OS D sb sa p) * su fun q => bi (OR (gb sb) (ga sa) (off D sb sa) q s)) ≤ Q4 fun v w s t => bi (DP D sb sa v s w t) := by
  have pp := pl_12 h.hc
  have hc := h.hc
  have ne1 : pl c 1 ≠ c := by have : pl c 1 = (c + 1) % 3 := rfl; omega
  have ps : p ≠ s := fun e => by
    have h1 := h.hp
    rw [e, h.hs] at h1
    have : pl c 1 = (c + 1) % 3 := rfl
    have : pl c 2 = (c + 2) % 3 := rfl
    omega
  -- two edges
  have x1 : ∀ v w, OL (gb sb) (ga sa) (off D sb sa) v p = true → OR (gb sb) (ga sa) (off D sb sa) w s = true → DP D sb sa v p w s = true := fun v w r1 r2 => by
    have j1 := h.spec r1
    have j2 := h.or_spec r2
    exact dp_true (ol_op v p r1) (or_op w s r2) (by rw [j1, j2]; exact ne1) (Or.inl ⟨beq_iff.1 (Bool.and_eq_true_iff.1 r1).2, beq_iff.1 (Bool.and_eq_true_iff.1 r2).2, by rw [j1, j2, pp.2.1]⟩)
  have x2 : ∀ v w, OR (gb sb) (ga sa) (off D sb sa) v s = true → OL (gb sb) (ga sa) (off D sb sa) w p = true → DP D sb sa v s w p = true := fun v w r1 r2 => by
    have j1 := h.or_spec r1
    have j2 := h.spec r2
    exact dp_true (or_op v s r1) (ol_op w p r2) (by rw [j1, j2]; exact ne1.symm) (Or.inr ⟨beq_iff.1 (Bool.and_eq_true_iff.1 r1).2, beq_iff.1 (Bool.and_eq_true_iff.1 r2).2, by rw [j1, j2, pp.2.1]⟩)
  have low : ∀ v w, bi (OL (gb sb) (ga sa) (off D sb sa) v p) * bi (OR (gb sb) (ga sa) (off D sb sa) w s) + bi (OR (gb sb) (ga sa) (off D sb sa) v s) * bi (OL (gb sb) (ga sa) (off D sb sa) w p) ≤
      su fun s => su fun t => bi (DP D sb sa v s w t) := fun v w => by
    have nn : ∀ s t, 0 ≤ bi (DP D sb sa v s w t) := fun _ _ => bi_nonneg _
    have k1 := su_ge2 nn p s
    have k2 := su_ge2 nn s p
    have k3 : bi (DP D sb sa v p w s) + bi (DP D sb sa v s w p) ≤ su fun s => su fun t => bi (DP D sb sa v s w t) := by
      have r1 := su_ge (F := fun t => bi (DP D sb sa v p w t)) (fun _ => bi_nonneg _) s
      have r2 := su_ge (F := fun t => bi (DP D sb sa v s w t)) (fun _ => bi_nonneg _) p
      have r3 : (su fun x => bi (decide (p = x)) * (su fun t => bi (DP D sb sa v p w t)) + bi (decide (s = x)) * su fun t => bi (DP D sb sa v s w t)) ≤ su fun x => su fun t => bi (DP D sb sa v x w t) := by
        refine su_le fun x => ?_
        have n0 : 0 ≤ su fun t => bi (DP D sb sa v x w t) := su_nonneg fun _ => bi_nonneg _
        by_cases e : p = x
        · subst e; rw [decide_eq_true rfl, decide_eq_false ps.symm, bi_true (p := true) rfl, bi_false (p := false) rfl]; omega
        · by_cases e' : s = x
          · subst e'; rw [decide_eq_true rfl, decide_eq_false e, bi_true (p := true) rfl, bi_false (p := false) rfl]; omega
          · rw [decide_eq_false e, decide_eq_false e', bi_false (p := false) rfl]; omega
      rw [su_add, su_eq p fun _ => su fun t => bi (DP D sb sa v p w t), su_eq s fun _ => su fun t => bi (DP D sb sa v s w t)] at r3
      omega
    refine Int.le_trans (Int.add_le_add ?_ ?_) k3
    · rw [← bi_and]; exact bi_le fun r => x1 v w (Bool.and_eq_true_iff.1 r).1 (Bool.and_eq_true_iff.1 r).2
    · rw [← bi_and]; exact bi_le fun r => x2 v w (Bool.and_eq_true_iff.1 r).1 (Bool.and_eq_true_iff.1 r).2
  have k := su_le fun v => su_le (low v)
  rw [os_ct]
  refine Int.le_trans (Int.le_of_eq ?_) k
  have e1 := su_mul (fun v => bi (OL (gb sb) (ga sa) (off D sb sa) v p)) fun w => bi (OR (gb sb) (ga sa) (off D sb sa) w s)
  have e2 := su_mul (fun v => bi (OR (gb sb) (ga sa) (off D sb sa) v s)) fun w => bi (OL (gb sb) (ga sa) (off D sb sa) w p)
  rw [su_congr fun v => su_add _ _, su_add, e1, e2, Int.mul_comm (su fun v => bi (OR (gb sb) (ga sa) (off D sb sa) v s))]
  omega

/-- the numbers of the special edges -/
theorem Cor.kl (h : Cor R L a b D sb sa c μ τ β p s) : 0 ≤ ct (OS D sb sa p) ∧ 0 ≤ ct (OS (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s) ∧ ct (OS D sb sa p) + ct (OS (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s) ≤ R := by
  have cM := ct_types (D := D) (sb := sb) (sa := sa)
  have hM := h.drw.hM
  have k1 : ct (OS D sb sa p) ≤ ct (OL (gb sb) (ga sa) (off D sb sa)) := su_le fun q => su_le fun t => bi_le fun r => (Bool.and_eq_true_iff.1 r).1
  have k2 : ct (OS (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s) ≤ ct (OR (gb sb) (ga sa) (off D sb sa)) := by
    rw [← mir_ctL h.near]; exact su_le fun q => su_le fun t => bi_le fun r => (Bool.and_eq_true_iff.1 r).1
  exact ⟨ct_nonneg _, ct_nonneg _, by omega⟩
/-- **The number of crossings in terms of the two corners.** `k` and `l` are the numbers of the special edges. The last term on the left side belongs to the pairs of vertices in the wrong order. -/
theorem Cor.star (h : Cor R L a b D sb sa c μ τ β p s) {k l : Int} (hk : k = ct (OS D sb sa p)) (hl : l = ct (OS (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s)) :
    tri a (3 * a - m) * tri b (3 * b - n) + 4 * (k * (V0 a b β + τ * (a - 1))) + 4 * ((a - 1) * (k * k - k)) + 4 * (l * (V0 a b β + μ * (a - 1))) + 4 * ((a - 1) * (l * l - l)) + 4 * (k * l) + SP D sb sa a b c
        + (XT D sb sa a c p + XT (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) a (2 - c) s) + (XY D sb sa c + XY (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c)) + 4 * (su fun q => su fun p => bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p) ≤
      4 * crossings D + 4 * (k * NL D sb sa p) + 4 * (l * NL (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s) + (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) := by
  have hN := h.near
  have h' := h.mir
  have z := h.drw.reg.sizes
  have r2 := h.drw.reg.few
  have parts := hN.parts
  have rot := hN.surplus_rot h.hc
  have ix := mir_index h.hc
  have s1 := h.side_ge hk
  have s2 := h'.side_ge hl
  rw [mir_SXB hN (pl_lt _ _), ix.1] at s2
  have g1 := gL_split (D := D) (sb := sb) (sa := sa) (p := p)
  have g2 := gL_split (D := Stable.mir D) (sb := fun v => 6 - sb v) (sa := fun s => 6 - sa s) (p := s)
  rw [mir_gL hN] at g2
  -- the other edges
  have v1 := edges_ge (OF D sb sa p) (fun q t => 2 * EL D sb sa q t) (v := b) fun q t r => h.other_ge r
  have v2 := edges_ge (OF (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s) (fun q t => 2 * EL (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) q t) (v := b) fun q t r => h'.other_ge r
  have pull : ∀ (O : Fin n → Fin m → Bool) (V : Fin n → Fin m → Int), (su fun q => su fun p => bi (O q p) * (2 * V q p)) = 2 * su fun q => su fun p => bi (O q p) * V q p := fun O V => by
    rw [← su_smul]; refine su_congr fun q => ?_
    rw [← su_smul]; exact su_congr fun p => Int.mul_left_comm _ _ _
  rw [pull] at v1 v2
  have dx := h.dx_le
  have e1 : (ct fun q t => OR (gb sb) (ga sa) (off D sb sa) q t && !decide (s = t)) = ct (OF (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s) :=
    su_congr fun q => su_congr fun t => congrArg bi (by unfold OF; rw [mir_OL hN])
  rw [e1] at dx
  have f1 := ct_nonneg (OF D sb sa p)
  have f2 := ct_nonneg (OF (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s)
  have dx' := Int.mul_le_mul_of_nonneg_left (by have := h.drw.hM; omega : 8 * MM D sb sa ≤ b) (by omega : 0 ≤ ct (OF D sb sa p) + ct (OF (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s))
  -- the pairs
  have dp := h.dp_ge
  have e2 : (su fun q => bi (OR (gb sb) (ga sa) (off D sb sa) q s)) = l := by
    rw [hl, os_ct]; exact su_congr fun q => congrArg bi (mir_OL hN q s).symm
  rw [e2, ← hk] at dp
  have e3 : (ct (OF D sb sa p) + ct (OF (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s)) * (8 * MM D sb sa) = 8 * ((ct (OF D sb sa p) + ct (OF (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s)) * MM D sb sa) := Int.mul_left_comm _ _ _
  have e4 : (ct (OF D sb sa p) + ct (OF (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s)) * (b : Int) = b * ct (OF D sb sa p) + b * ct (OF (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s) := by grind
  have s1 : _ ≤ 4 * gS D sb sa p + SXB D sb sa a (pl c 1) + 4 * (k * NL D sb sa p) := s1
  have s2 : _ ≤ 4 * gS (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s + SXB D sb sa a c + 4 * (l * NL (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s) := s2
  have x0 := Int.mul_nonneg (by omega : 0 ≤ ct (OF D sb sa p) + ct (OF (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s)) (by omega : 0 ≤ (b : Int))
  unfold SP
  omega
end
end BookCrossing.Stable
