import BookCrossing.Square.SideAll
/-!
# Few vertices of `A_{c+2}` have a wrong edge to `B_c`

Every vertex of `A_{c+2}` that has a wrong edge to `B_c` and is not among the last `a / q` vertices costs at least `b`, unless the surplus is at least `a b / (5 q)` (`Cor.clean_q`).
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

/-- `10 ^ 24` -/
local notation "𝓔" => (1000000000000000000000000 : Int)

section
variable {n m : Nat} {J : Fin n → Nat} {I : Fin m → Nat} {Rb : Fin n → Fin n → Bool} {Ra : Fin m → Fin m → Bool} {f : Fin n → Fin m → Nat}
/-- one wrong edge in the middle of the two groups -/
theorem conflict_one_q (hb : Ord J Rb) (ha : Ord I Ra) {j i : Nat} {a b q : Int} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hq : 1 ≤ q) {v : Fin n} {c : Fin m} (hv : J v = j) (hc : I c = i) (hf : f v c ≠ 0)
    (gv : b ≤ q * rg Rb v) (gc : a ≤ 8 * lf Ra c) (row : 100 * wr I f i v ≤ a) (col : 2 * (q * wc J f j c) ≤ b) :
    a * b ≤ 20 * (q * Q4 fun v w s t => bi (SK J I Rb Ra f j i v w s t)) := by
  have k1 : rg Rb v - wc J f j c ≤ su fun w => bi (Rb v w && !Nat.beq (f v c) (f w c)) := by
    unfold rg wc
    rw [← su_sub]
    refine su_le fun w => ?_
    cases e : Rb v w
    · have := bi_nonneg (Nat.beq (J w) j && !Nat.beq (f w c) 0)
      rw [Bool.false_and, bi_false (p := false) rfl]; omega
    · rw [Bool.true_and, bi_true (p := true) rfl]
      by_cases g : f v c = f w c
      · rw [← g, beq_ne hf, beq_iff.2 ((hb.grp v w e).symm.trans hv), Nat.beq_refl]; decide
      · rw [beq_ne g]
        have := bi_nonneg (Nat.beq (J w) j && !Nat.beq (f w c) 0)
        rw [Bool.not_false, bi_true (p := true) rfl]; omega
  have k2 : lf Ra c - wr I f i v ≤ su fun s => bi (Ra s c && !Nat.beq (f v c) (f v s)) := by
    unfold lf wr
    rw [← su_sub]
    refine su_le fun s => ?_
    cases e : Ra s c
    · have := bi_nonneg (Nat.beq (I s) i && !Nat.beq (f v s) 0)
      rw [Bool.false_and, bi_false (p := false) rfl]; omega
    · rw [Bool.true_and, bi_true (p := true) rfl]
      by_cases g : f v c = f v s
      · rw [← g, beq_ne hf, beq_iff.2 ((ha.grp s c e).trans hc), Nat.beq_refl]; decide
      · rw [beq_ne g]
        have := bi_nonneg (Nat.beq (I s) i && !Nat.beq (f v s) 0)
        rw [Bool.not_false, bi_true (p := true) rfl]; omega
  have k3 : (su fun w => bi (Rb v w && !Nat.beq (f v c) (f w c))) * (su fun s => bi (Ra s c && !Nat.beq (f v c) (f v s))) ≤ Q4 fun v w s t => bi (SK J I Rb Ra f j i v w s t) := by
    rw [← su_mul]
    refine Int.le_trans (su_le fun w => su_le fun s => ?_) (su_ge (F := fun v => su fun w => su fun s => su fun t => bi (SK J I Rb Ra f j i v w s t)) (fun v => su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _) v)
    refine Int.le_trans ?_ (su_ge (F := fun t => bi (SK J I Rb Ra f j i v w s t)) (fun _ => bi_nonneg _) c)
    rw [← bi_and]
    refine bi_le fun r => ?_
    simp only [Bool.and_eq_true] at r
    obtain ⟨⟨e1, e2⟩, e3, e4⟩ := r
    exact SK_true hv ((ha.grp s c e3).trans hc) e1 e3 (not_beq_iff.1 e4) (not_beq_iff.1 e2)
  generalize (su fun w => bi (Rb v w && !Nat.beq (f v c) (f w c))) = X at k1 k3
  generalize (su fun s => bi (Ra s c && !Nat.beq (f v c) (f v s))) = Y at k2 k3
  have k4 := Int.mul_le_mul_of_nonneg_left k1 (by omega : 0 ≤ q)
  rw [Int.mul_sub] at k4
  have k5 := Int.mul_le_mul (by omega : a ≤ 10 * Y) (by omega : b ≤ 2 * (q * X)) hb0 (by omega)
  have k6 := Int.mul_le_mul_of_nonneg_left k3 (by omega : 0 ≤ q)
  have e : 10 * Y * (2 * (q * X)) = 20 * (q * (X * Y)) := by grind
  omega
/-- **The conflict** for all vertices of the left group that are not among the last `b / q` ones -/
theorem conflict_q (hb : Ord J Rb) (ha : Ord I Ra) {j i : Nat} {a b q : Int} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hq : 1 ≤ q)
    (row : ∀ v, J v = j → b ≤ q * rg Rb v → 100 * wr I f i v ≤ a) (col : ∀ t, I t = i → a ≤ 8 * lf Ra t → 2 * (q * wc J f j t) ≤ b)
    (V : Fin n → Bool) (T : Fin m → Bool) (hV : ∀ v, V v = true → J v = j ∧ b ≤ q * rg Rb v ∧ 1 ≤ wr I f i v) (hT : ∀ t, T t = true → I t = i ∧ a ≤ 8 * lf Ra t ∧ 1 ≤ wc J f j t) :
    a * b ≤ 20 * (q * Q4 fun v w s t => bi (SK J I Rb Ra f j i v w s t)) ∨
      (su fun v => bi (V v)) * (100 * (su fun t => bi (T t)) - a) ≤ 100 * Q4 fun v w s t => bi (SK J I Rb Ra f j i v w s t) := by
  by_cases H : ∃ v c, J v = j ∧ I c = i ∧ f v c ≠ 0 ∧ b ≤ q * rg Rb v ∧ a ≤ 8 * lf Ra c
  · obtain ⟨v, c, h1, h2, h3, h4, h5⟩ := H
    exact Or.inl (conflict_one_q hb ha ha0 hb0 hq h1 h2 h3 h4 h5 (row v h1 h4) (col c h2 h5))
  · right
    show _ ≤ 100 * su fun v => su fun w => su fun s => su fun t => bi (SK J I Rb Ra f j i v w s t)
    rw [← su_smul' (100 * (su fun t => bi (T t)) - a) fun v => bi (V v), ← su_smul 100 fun v => su fun w => su fun s => su fun t => bi (SK J I Rb Ra f j i v w s t)]
    refine su_le fun v => ?_
    cases e : V v
    · rw [bi_false (p := false) rfl, Int.zero_mul]
      have : 0 ≤ su fun w => su fun s => su fun t => bi (SK J I Rb Ra f j i v w s t) := su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
      omega
    · rw [bi_true (p := true) rfl, Int.one_mul]
      obtain ⟨v1, v2, v3⟩ := hV v e
      obtain ⟨c, hc⟩ := su_exists v3
      have hc := Bool.and_eq_true_iff.1 hc
      have c1 := beq_iff.1 hc.1
      have c2 := not_beq_iff.1 hc.2
      have r1 := row v v1 v2
      have k1 : (su fun t => bi (T t)) - wr I f i v ≤ su fun t => bi (T t && Nat.beq (f v t) 0) := by
        unfold wr
        rw [← su_sub]
        refine su_le fun t => ?_
        cases g : T t
        · have := bi_nonneg (Nat.beq (I t) i && !Nat.beq (f v t) 0)
          rw [Bool.false_and, bi_false (p := false) rfl]; omega
        · rw [beq_iff.2 (hT t g).1, Bool.true_and, Bool.true_and]
          cases Nat.beq (f v t) 0 <;> decide
      have k2 : (su fun t => bi (T t && Nat.beq (f v t) 0)) ≤ su fun w => su fun s => su fun t => bi (SK J I Rb Ra f j i v w s t) := by
        have cm : (su fun w => su fun s => su fun t => bi (SK J I Rb Ra f j i v w s t)) = su fun t => su fun w => su fun s => bi (SK J I Rb Ra f j i v w s t) := by
          rw [su_comm fun t w => su fun s => bi (SK J I Rb Ra f j i v w s t)]
          exact su_congr fun w => su_comm _
        rw [cm]
        refine su_le fun t => ?_
        cases g : (T t && Nat.beq (f v t) 0)
        · exact su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
        · have g := Bool.and_eq_true_iff.1 g
          obtain ⟨t1, t2, t3⟩ := hT t g.1
          obtain ⟨r, hr⟩ := su_exists t3
          have hr := Bool.and_eq_true_iff.1 hr
          have r1 := beq_iff.1 hr.1
          have r2 := not_beq_iff.1 hr.2
          have f0 := beq_iff.1 g.2
          refine Int.le_trans ?_ (su_ge2 (F := fun w s => bi (SK J I Rb Ra f j i v w s t)) (fun _ _ => bi_nonneg _) r c)
          have q1 : ¬a ≤ 8 * lf Ra c := fun z => H ⟨v, _, v1, c1, c2, v2, z⟩
          have q2 : ¬b ≤ q * rg Rb r := fun z => H ⟨r, t, r1, t1, r2, z, t2⟩
          have o1 : Rb v r = true := by
            rcases hb.tot v r (v1.trans r1.symm) with z | z | z
            · subst z; exact absurd v2 q2
            · exact z
            · exfalso
              have : rg Rb v ≤ rg Rb r := su_le fun w => bi_le fun y => hb.tra _ _ _ z y
              have := Int.mul_le_mul_of_nonneg_left this (by omega : 0 ≤ q)
              omega
          have o2 : Ra c t = true := by
            rcases ha.tot _ t (c1.trans t1.symm) with z | z | z
            · subst z; exact absurd t2 q1
            · exact z
            · exfalso
              have : lf Ra t ≤ lf Ra c := su_le fun w => bi_le fun y => ha.tra _ _ _ y z
              omega
          rw [bi_true (SK_true v1 c1 o1 o2 (by rw [f0]; exact fun z => c2 z.symm) (by rw [f0]; exact fun z => r2 z.symm))]
          decide
      omega
end

section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int} {p s : Fin m}
/-- **The vertices of `A_{c+2}`, except for the last one, have few wrong edges to the right neighbour.** -/
theorem Cor.few_right (h : Cor R L a b D sb sa c μ τ β p s) {s : Fin m} (js : ga sa s = pl c 2) (r : 1 ≤ rg (LA D sa) s) : 100 * yr (gb sb) (ga sa) (off D sb sa) s ≤ b := by
  have z := h.drw.reg.sizes
  have r2 := h.drw.reg.few
  have oa := ord_a (D := D) h.near.ra
  obtain ⟨H, H0, H1, _, _, H2⟩ := h.drw.dev_b
  have u := (H2 _ h.hc).2
  have u' := (H2 _ h.hc).1
  rw [h.u0] at u u'
  have aH : (𝓔) * H ≤ a * H := Int.mul_le_mul_of_nonneg_right z.1 H0
  obtain ⟨t, ht⟩ := su_exists r
  have it := (oa.grp s t ht).symm.trans js
  have pt : LA D sa p t = true := oa.first h.lp (it.trans h.hp.symm) (ex_su (P := fun u => LA D sa u t) ht)
  have k0 := h.few_left pt
  have k1 : XA D sb sa b s t ≤ 9 * (b * R) := by
    refine Int.le_trans ?_ h.drw.surplus_le
    refine Int.le_trans ?_ (T_le (D := D) (sb := sb) (sa := sa) (a := a) (b := b))
    have k := su_ge2 (F := fun s t => bi (LA D sa s t) * XA D sb sa b s t) (fun _ _ => Int.mul_nonneg (bi_nonneg _) (W3_nonneg _ _)) s t
    have k : bi (LA D sa s t) * XA D sb sa b s t ≤ TA b D sb sa := k
    rw [ht, bi_true (p := true) rfl, Int.one_mul] at k
    have := TB_nonneg (D := D) (sb := sb) (sa := sa) (a := a)
    omega
  rw [h.XA2 ht js] at k1
  have ye := yl_eq (off_lt D sb sa) (J := gb sb) (I := ga sa) t
  have ze := yr_eq (off_lt D sb sa) (J := gb sb) (I := ga sa) s
  have et := edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) t
  have k3 := few_num (b := b) (R := R) (z := yr (gb sb) (ga sa) (off D sb sa) s - sig' (gb sb) (ga sa) (off D sb sa) t + μ) (by omega) (by omega) (by
    refine Int.le_trans ?_ k1
    have h1 := mul_succ_nonneg (-β - (sig' (gb sb) (ga sa) (off D sb sa) t + sig (gb sb) (ga sa) (off D sb sa) t) + mu' (gb sb) (ga sa) (off D sb sa) s)
    have h2 := mul_succ_nonneg (-τ + mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t)
    have e : -(yr (gb sb) (ga sa) (off D sb sa) s - sig' (gb sb) (ga sa) (off D sb sa) t + μ) =
        -μ - (mu (gb sb) (ga sa) (off D sb sa) s + mu' (gb sb) (ga sa) (off D sb sa) s) + sig' (gb sb) (ga sa) (off D sb sa) t := by omega
    rw [e]
    unfold wt3; omega)
  omega

/-- the vertices of `A_{c+2}` with a wrong edge to `B_c`, except for the last `a / q` ones -/
def TQ (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (a c : Nat) (q : Int) : Int :=
  su fun s => bi (Nat.beq (ga sa s) (pl c 2) && (!cln D sb sa s && !decide (q * rg (LA D sa) s < (a : Int))))
theorem TQ_nonneg (q : Int) : 0 ≤ TQ D sb sa a c q := su_nonneg fun _ => bi_nonneg _

/-- **Each of these vertices costs at least `b`.** -/
theorem Cor.clean_q (h : Cor R L a b D sb sa c μ τ β p s) {q : Int} (hq : 8 ≤ q) (hL : 2 * q ≤ L) (hS : 5 * (q * SP D sb sa a b c) < a * b) : b * TQ D sb sa a c q ≤ 4 * SQL D sb sa (pl c 2) := by
  have hN := h.near
  have hc := h.hc
  have ob := ord_b (D := D) hN.rb
  have oa := ord_a (D := D) hN.ra
  have pp := pl_12 hc
  have sz := h.sizes
  have z := h.drw.reg.sizes
  have r2 := h.drw.reg.few
  have T := h.drw.surplus_le
  obtain ⟨H, H0, H1, _, _, H2⟩ := h.drw.dev_b
  have u := (H2 _ hc).1
  have u' := (H2 _ hc).2
  rw [h.u0] at u u'
  have aH : (𝓔) * H ≤ a * H := Int.mul_le_mul_of_nonneg_right z.1 H0
  have z2 := Int.mul_le_mul_of_nonneg_left (by omega : 𝓔 * R ≤ b) (by omega : 0 ≤ (b : Int))
  have z4 := mul_self_nonneg (b : Int)
  rw [Int.mul_left_comm] at z2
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
  have s1 := sxb_le (b := b) hN hc
  have u1 := few_pairs (by omega) k u (by omega : 100 * SXB D sb sa a c ≤ b * b)
  -- the other ones
  have g1 := split_group (gb sb) c fun w => decide (xl (gb sb) (ga sa) (off D sb sa) w = 0)
  have g2 := cut_ends (gb sb) c (fun w => !decide (xl (gb sb) (ga sa) (off D sb sa) w = 0)) fun w => decide (8 * lf (LB D sb) w < (b : Int))
  have g3 := few_ends ob c (B := b) (by omega)
  -- the conflict
  have cl := conflict_q (f := fun s v => off D sb sa v s) oa ob (j := pl c 2) (i := c) (a := b) (b := a) (q := q) (by omega) (by omega) (by omega)
    (fun v r g => by
      have g : (a : Int) ≤ q * rg (LA D sa) v := g
      have rn := rg_nonneg (R := LA D sa) v
      have := h.few_right r (by
        rcases (by omega : rg (LA D sa) v = 0 ∨ 1 ≤ rg (LA D sa) v) with e | e
        · rw [e, Int.mul_zero] at g; omega
        · exact e)
      unfold yr at this; rw [r, pp.2.2.1] at this; exact this)
    (fun t r g => by
      have x0 : 0 ≤ xl (gb sb) (ga sa) (off D sb sa) t := su_nonneg fun _ => bi_nonneg _
      have := Int.le_trans (Int.mul_le_mul_of_nonneg_right hL x0) (hN.left_b t g)
      rw [Int.mul_assoc] at this
      unfold xl at this; rw [r] at this; exact this)
    (fun v => Nat.beq (ga sa v) (pl c 2) && (!cln D sb sa v && !decide (q * rg (LA D sa) v < (a : Int))))
    (fun t => Nat.beq (gb sb t) c && (!decide (xl (gb sb) (ga sa) (off D sb sa) t = 0) && !decide (8 * lf (LB D sb) t < (b : Int))))
    (fun v r => by
      unfold cln at r
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff] at r
      obtain ⟨r1, r2, r3⟩ := r
      have r4 : 0 ≤ yr (gb sb) (ga sa) (off D sb sa) v := su_nonneg fun _ => bi_nonneg _
      refine ⟨r1, by omega, ?_⟩
      have : 1 ≤ yr (gb sb) (ga sa) (off D sb sa) v := by omega
      unfold yr at this; rw [r1, pp.2.2.1] at this; exact this)
    (fun v r => by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff] at r
      obtain ⟨r1, r2, r3⟩ := r
      have r4 : 0 ≤ xl (gb sb) (ga sa) (off D sb sa) v := su_nonneg fun _ => bi_nonneg _
      refine ⟨r1, by omega, ?_⟩
      have : 1 ≤ xl (gb sb) (ga sa) (off D sb sa) v := by omega
      unfold xl at this; rw [r1] at this; exact this)
  have le : (Q4 fun s t v w => bi (SK (ga sa) (gb sb) (LA D sa) (LB D sb) (fun s v => off D sb sa v s) (pl c 2) c s t v w)) ≤ SQL D sb sa (pl c 2) := by
    unfold SQL
    rw [q4_out fun v w s t => bi (Nat.beq (ga sa s) (pl c 2)) * (bi (SL D sb sa v w s t) + bi (SL2 D sb sa v w s t))]
    refine su_le fun s => su_le fun t => su_le fun v => su_le fun w => ?_
    dsimp only
    cases r : SK (ga sa) (gb sb) (LA D sa) (LB D sb) (fun s v => off D sb sa v s) (pl c 2) c s t v w
    · exact Int.mul_nonneg (bi_nonneg _) (Int.add_nonneg (bi_nonneg _) (bi_nonneg _))
    · unfold SK at r
      have r := Bool.and_eq_true_iff.1 r
      have r1 := Bool.and_eq_true_iff.1 r.1
      have r2 := Bool.and_eq_true_iff.1 r.2
      have r3 := Bool.and_eq_true_iff.1 r2.1
      have e1 := beq_iff.1 r1.1
      have e2 := beq_iff.1 r1.2
      have e3 := oa.grp s t r3.1
      have q : SL D sb sa v w s t = true := by
        unfold SL nL
        rw [nov_false h.drw.hI, r3.1, r3.2, r2.2, ← e3, e2, e1, pp.2.2.1, Nat.beq_refl]; rfl
      have := bi_nonneg (SL2 D sb sa v w s t)
      rw [e1, Nat.beq_refl, q, bi_true (p := true) rfl]; omega
  have y6 := SQL_nonneg (D := D) (sb := sb) (sa := sa) (pl c 2)
  have q0 := TQ_nonneg (D := D) (sb := sb) (sa := sa) (a := a) (c := c) q
  have x1 : 4 * SQL D sb sa (pl c 2) ≤ SP D sb sa a b c := by
    have n0 := SXB_nonneg (D := D) (sb := sb) (sa := sa) a (pl c 2)
    have n2 := SXA_nonneg (D := D) (sb := sb) (sa := sa) b c
    have n3 := SXA_nonneg (D := D) (sb := sb) (sa := sa) b (pl c 1)
    have n4 := SXA_nonneg (D := D) (sb := sb) (sa := sa) b (pl c 2)
    have y1 := SQR_nonneg (D := D) (sb := sb) (sa := sa) c
    have y2 := SQR_nonneg (D := D) (sb := sb) (sa := sa) (pl c 1)
    have y3 := SQR_nonneg (D := D) (sb := sb) (sa := sa) (pl c 2)
    have y4 := SQL_nonneg (D := D) (sb := sb) (sa := sa) c
    have y5 := SQL_nonneg (D := D) (sb := sb) (sa := sa) (pl c 1)
    unfold SP; omega
  rcases cl with g | g
  · exfalso
    have p1 := Int.mul_le_mul_of_nonneg_left le (by omega : 0 ≤ q)
    have p2 := Int.mul_le_mul_of_nonneg_left x1 (by omega : 0 ≤ q)
    rw [Int.mul_left_comm] at p2
    rw [Int.mul_comm (a : Int)] at hS
    omega
  · have g : TQ D sb sa a c q * (100 * (su fun t => bi (Nat.beq (gb sb t) c && (!decide (xl (gb sb) (ga sa) (off D sb sa) t = 0) && !decide (8 * lf (LB D sb) t < (b : Int))))) - b) ≤ 100 * _ := g
    have q1 := Int.mul_le_mul_of_nonneg_left (by omega : 50 * (b : Int) ≤ 100 * (su fun t => bi (Nat.beq (gb sb t) c && (!decide (xl (gb sb) (ga sa) (off D sb sa) t = 0) && !decide (8 * lf (LB D sb) t < (b : Int))))) - b) q0
    have q2 : TQ D sb sa a c q * (50 * (b : Int)) = 50 * (b * TQ D sb sa a c q) := by grind
    omega
end
end BookCrossing.Stable
