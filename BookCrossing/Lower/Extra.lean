import BookCrossing.Lower.Cells
import BookCrossing.Lower.Small
/-!
# Further wrong edges between `B_{c+2}` and `A_{c+2}`

Let the surplus `T` be small, `1000 T ≤ a`. The wrong edges with `f = 2` between `B_{c+2}` and `A_{c+2}`, except those at the first vertex `p` of `A_{c+2}`, are called cells. They save crossings.
If there is a cell, then it belongs to one of the last vertices of `B_{c+2}` (`Fine.cell_late`), and almost all vertices of `B_{c+2}` have exactly one wrong edge to the left neighbour, with `f = 2` (`Fine.cell_left`).
Therefore the words of the vertices with cells cost what is needed for `cells`, and we get the bound `Fine.extra` for everything that the cells save.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- a drawing with a small surplus; `p` is the first vertex of `A_{c+2}` and `s` the last vertex of `A_{c+1}`, and the other vertices of `A_{c+1}` have only few wrong edges to `B_{c+2}` -/
structure Fine {m n : Nat} (C : Int) (L a b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (c : Nat) (μ τ β : Int) (p s : Fin m) : Prop where
  main : Main C L a b D sb sa c μ τ β
  hL : 1000 ≤ L
  ha : 1000000 ≤ a
  hab : a ≤ b
  hT : 1000 * surplus D sb sa a b ≤ a
  hp : ga sa p = pl c 2
  lp : lf (LA D sa) p = 0
  hs : ga sa s = pl c 1
  ls : rg (LA D sa) s = 0
  hE : 4 * (su fun t => bi (LA D sa t s) * yr (gb sb) (ga sa) (off D sb sa) t) ≤ surplus D sb sa a b
  hF : 4 * (su fun t => bi (LA D sa p t) * yl (gb sb) (ga sa) (off D sb sa) t) ≤ surplus D sb sa a b

section
variable {m n L a b : Nat} {C : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int}
/-- no vertex of `A_{c+2}` has a wrong edge to `B_c`, except for those near the end -/
theorem Main.no_unclean (h : Main C L a b D sb sa c μ τ β) (hL : 1000 ≤ L) (ha : 1000000 ≤ a) (hab : a ≤ b) (hT : 1000 * surplus D sb sa a b ≤ a) :
    TT D sb sa a c = 0 ∧ ∀ s, ga sa s = pl c 2 → (a : Int) ≤ 8 * rg (LA D sa) s → yr (gb sb) (ga sa) (off D sb sa) s = 0 := by
  have T0 := surplus_nonneg (D := D) (sb := sb) (sa := sa) (a := a) (b := b)
  have q1 : (a : Int) * 1000 ≤ a * b := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have q2 : (b : Int) * 1000 ≤ b * b := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have cl := h.clean hL (by omega) (by omega) (by omega)
  have q0 : 0 ≤ TT D sb sa a c := su_nonneg fun _ => bi_nonneg _
  have z : TT D sb sa a c = 0 := by
    rcases (by omega : TT D sb sa a c = 0 ∨ 1 ≤ TT D sb sa a c) with g | g
    · exact g
    · have := Int.mul_le_mul_of_nonneg_left g (by omega : 0 ≤ (b : Int)); omega
  refine ⟨z, fun s js rs => ?_⟩
  by_cases g : yr (gb sb) (ga sa) (off D sb sa) s = 0
  · exact g
  · exfalso
    have k := ex_su (P := fun s => Nat.beq (ga sa s) (pl c 2) && (!decide (yr (gb sb) (ga sa) (off D sb sa) s = 0) && !decide (8 * rg (LA D sa) s < (a : Int)))) (w := s) (by
      rw [beq_iff.2 js, decide_eq_false g, decide_eq_false (by omega)]; rfl)
    unfold TT at z; omega
theorem sum_sq {y y' : Int} (hy : 0 ≤ y) (hy' : 0 ≤ y') : y + y' ≤ y * y + y * y' + y' * y' := by
  have h : ∀ y : Int, 0 ≤ y → y ≤ y * y := fun y hy => by
    rcases (by omega : y = 0 ∨ 1 ≤ y) with g | g
    · rw [g]; decide
    · have := Int.mul_le_mul_of_nonneg_right g hy; omega
  have h1 := h y hy
  have h2 := h y' hy'
  have := Int.mul_nonneg hy hy'
  omega
/-- the vertices of `A_{c+2}` except the first one have only few wrong edges to `B_{c+2}` -/
theorem Main.few_left (h : Main C L a b D sb sa c μ τ β) (hL : 1000 ≤ L) (ha : 1000000 ≤ a) (hab : a ≤ b) (hT : 1000 * surplus D sb sa a b ≤ a) {p : Fin m} (hp : ga sa p = pl c 2) (lp : lf (LA D sa) p = 0) :
    4 * (su fun t => bi (LA D sa p t) * yl (gb sb) (ga sa) (off D sb sa) t) ≤ SXA D sb sa b (pl c 2) := by
  have oa := ord_a (D := D) h.few.near.ra
  have sz := oa.size p
  rw [hp, h.sizes.2.2.1] at sz
  have cl := (h.no_unclean hL ha hab hT).2 p hp (by omega)
  have hm := h.hμ
  have tau := h.hτ
  refine Int.le_trans ?_ (su_ge (F := fun s => su fun t => bi (LA D sa s t) * (bi (Nat.beq (ga sa s) (pl c 2)) * XA D sb sa b s t)) (fun s => su_nonneg fun t => Int.mul_nonneg (bi_nonneg _) (Int.mul_nonneg (bi_nonneg _) (XA_nonneg _ _))) p)
  rw [← su_smul]
  refine su_le fun t => ?_
  rw [Int.mul_left_comm]
  refine bi_mul_le fun r => ?_
  have ey := edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) t
  rw [hp, Nat.beq_refl, bi_true (p := true) rfl, Int.one_mul, h.XA_clean r hp cl, yl_eq (off_lt D sb sa) t]
  have p1 := sum_sq ey.2.2.1 ey.2.2.2
  have p2 := Int.mul_nonneg (by omega : 0 ≤ β - τ) ey.2.2.1
  have p3 := Int.mul_nonneg (by omega : 0 ≤ β - μ) ey.2.2.2
  omega
theorem sxa_le (h : Close L a b D sb sa) {j : Nat} (hj : j < 3) : SXA D sb sa b j ≤ surplus D sb sa a b := by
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

/-- **Both sides at once.** -/
theorem Main.fine (h : Main C L a b D sb sa c μ τ β) (hL : 1000 ≤ L) (ha : 1000000 ≤ a) (hab : a ≤ b) (hT : 1000 * surplus D sb sa a b ≤ a) {p s : Fin m} (hp : ga sa p = pl c 2) (lp : lf (LA D sa) p = 0)
    (hs : ga sa s = pl c 1) (ls : rg (LA D sa) s = 0) :
    Fine C L a b D sb sa c μ τ β p s ∧ Fine C L a b (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) τ μ β s p := by
  have hN := h.few.near
  have h' := h.mir
  have hc := h.hc
  have c1 := pl_lt c 1
  have c2 := pl_lt c 2
  have i1 : 2 - pl c 1 = pl (2 - c) 2 ∧ 2 - pl c 2 = pl (2 - c) 1 := (by decide : ∀ c, c < 3 → 2 - pl c 1 = pl (2 - c) 2 ∧ 2 - pl c 2 = pl (2 - c) 1) c hc
  have hs' : ga (fun s => 6 - sa s) s = pl (2 - c) 2 := by rw [mir_ga hN, hs, i1.1]
  have hp' : ga (fun s => 6 - sa s) p = pl (2 - c) 1 := by rw [mir_ga hN, hp, i1.2]
  have ls' : lf (LA (Stable.mir D) fun s => 6 - sa s) s = 0 := by rw [mir_lf_a hN]; exact ls
  have lp' : rg (LA (Stable.mir D) fun s => 6 - sa s) p = 0 := by rw [mir_rg_a hN]; exact lp
  have hT' : 1000 * surplus (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) a b ≤ a := by rw [mir_surplus hN]; exact hT
  have E := Int.le_trans (h.few_left hL ha hab hT hp lp) (sxa_le hN c2)
  have E' := Int.le_trans (h'.few_left hL ha hab hT' hs' ls') (sxa_le hN.mir (pl_lt _ _))
  rw [mir_surplus hN] at E'
  have e1 : (su fun t => bi (LA (Stable.mir D) (fun s => 6 - sa s) s t) * yl (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (Stable.mir D) (fun v => 6 - sb v) fun s => 6 - sa s) t) =
      su fun t => bi (LA D sa t s) * yr (gb sb) (ga sa) (off D sb sa) t := su_congr fun t => by rw [mir_LA hN, (mir_a hN t).2.2.1]
  have e2 : (su fun t => bi (LA (Stable.mir D) (fun s => 6 - sa s) t p) * yr (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (Stable.mir D) (fun v => 6 - sb v) fun s => 6 - sa s) t) =
      su fun t => bi (LA D sa p t) * yl (gb sb) (ga sa) (off D sb sa) t := su_congr fun t => by rw [mir_LA hN, (mir_a hN t).2.2.2.2.2]
  exact ⟨⟨h, hL, ha, hab, hT, hp, lp, hs, ls, by rw [e1] at E'; exact E', E⟩, ⟨h', hL, ha, hab, hT', hs', ls', hp', lp', by rw [e2, mir_surplus hN]; exact E, by rw [mir_surplus hN]; exact E'⟩⟩

/-- the words of the vertices of `B_{c+2}` -/
theorem Main.XB2 (h : Main C L a b D sb sa c μ τ β) {v w : Fin n} (r : LB D sb v w = true) (jv : gb sb v = pl c 2) : XB D sb sa a v w =
    wt3 (0 - (rho (gb sb) (ga sa) (off D sb sa) v + rho' (gb sb) (ga sa) (off D sb sa) v) + lam' (gb sb) (ga sa) (off D sb sa) w) (-2 + rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w)
      (0 - (lam' (gb sb) (ga sa) (off D sb sa) w + lam (gb sb) (ga sa) (off D sb sa) w) + rho' (gb sb) (ga sa) (off D sb sa) v) := by
  have pp := pl_12 h.hc
  rw [h.few.near.XB_eq r, jv, pp.2.2.1, pp.2.2.2, h.t0, h.t1, h.t2]
theorem sqr_le : 4 * (Q4 fun v w s t => bi (SR D sb sa v w s t)) ≤ surplus D sb sa a b := by
  have := surplus_parts (D := D) (sb := sb) (sa := sa) (a := a) (b := b)
  unfold surplus; omega
/-- an additional crossing of `B_j` and `A_j` -/
theorem sr_true (hI : ∀ q p, IV D sb sa q p = false) {v w : Fin n} {s t : Fin m} (h1 : LB D sb v w = true) (h2 : LA D sa s t = true) (h3 : ga sa s = gb sb v) (h4 : ga sa t = gb sb v)
    (h5 : off D sb sa v t ≠ off D sb sa v s) (h6 : off D sb sa v t ≠ off D sb sa w t) : SR D sb sa v w s t = true := by
  unfold SR nR slk
  rw [nov_false hI, h1, h2, h3, h4, Nat.beq_refl, beq_ne h5, beq_ne h6]; rfl

variable {p s : Fin m}
/-- **The cells belong to the last vertices of `B_{c+2}`.** -/
theorem Fine.cell_late (h : Fine C L a b D sb sa c μ τ β p s) {z : Fin n} {t : Fin m} (jz : gb sb z = pl c 2) (pt : LA D sa p t = true) (ft : off D sb sa z t = 2) : 2 * rg (LB D sb) z ≤ surplus D sb sa a b := by
  have hM := h.main
  have hN := hM.few.near
  have ob := ord_b (D := D) hN.rb
  have oa := ord_a (D := D) hN.ra
  have it : ga sa t = pl c 2 := (oa.grp p t pt).symm.trans h.hp
  have pp := pl_12 hM.hc
  by_cases g : off D sb sa z p = 2
  · -- two wrong edges at `z`
    have two : 2 ≤ rho' (gb sb) (ga sa) (off D sb sa) z := by
      have k : (su fun x => bi (decide (p = x)) + bi (decide (t = x))) ≤ rho' (gb sb) (ga sa) (off D sb sa) z := su_le fun x => by
        by_cases e1 : p = x
        · subst e1
          have e2 : t ≠ p := fun e => by rw [e, oa.irr] at pt; exact Bool.noConfusion pt
          rw [decide_eq_true rfl, decide_eq_false e2, h.hp, jz, g, Nat.beq_refl]; decide
        · by_cases e2 : t = x
          · subst e2
            rw [decide_eq_false e1, decide_eq_true rfl, it, jz, ft, Nat.beq_refl]; decide
          · rw [decide_eq_false e1, decide_eq_false e2]; exact bi_nonneg _
      rw [su_add, su_eq1, su_eq1] at k
      omega
    have key : ∀ w, 4 * bi (LB D sb z w) ≤ bi (LB D sb z w) * (bi (Nat.beq (gb sb z) (pl c 2)) * XB D sb sa a z w) + 4 * su fun t => bi (LA D sa t s) * bi (Nat.beq (gb sb w) (pl (ga sa t) 1) && !Nat.beq (off D sb sa w t) 0) := by
      intro w
      have n1 : 0 ≤ su fun t => bi (LA D sa t s) * bi (Nat.beq (gb sb w) (pl (ga sa t) 1) && !Nat.beq (off D sb sa w t) 0) := su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (bi_nonneg _)
      cases r : LB D sb z w
      · rw [bi_false (p := false) rfl]; omega
      · rw [bi_true (p := true) rfl, jz, Nat.beq_refl, bi_true (p := true) rfl, hM.XB2 r jz]
        by_cases f : wt3 (0 - (rho (gb sb) (ga sa) (off D sb sa) z + rho' (gb sb) (ga sa) (off D sb sa) z) + lam' (gb sb) (ga sa) (off D sb sa) w) (-2 + rho (gb sb) (ga sa) (off D sb sa) z + lam (gb sb) (ga sa) (off D sb sa) w)
            (0 - (lam' (gb sb) (ga sa) (off D sb sa) w + lam (gb sb) (ga sa) (off D sb sa) w) + rho' (gb sb) (ga sa) (off D sb sa) z) < 4
        · have f3 := (wt3_zero f).2.2
          have xe := xl_eq (off_lt D sb sa) (J := gb sb) (I := ga sa) w
          have jw : gb sb w = pl c 2 := (ob.grp z w r).symm.trans jz
          have k : xl (gb sb) (ga sa) (off D sb sa) w ≤ (su fun x => bi (decide (s = x))) + su fun t => bi (LA D sa t s) * bi (Nat.beq (gb sb w) (pl (ga sa t) 1) && !Nat.beq (off D sb sa w t) 0) := by
            unfold xl
            rw [← su_add]
            refine su_le fun x => ?_
            by_cases e1 : ga sa x = pl c 1
            · rcases oa.tot x s (e1.trans h.hs.symm) with e2 | e2 | e2
              · subst e2
                have := (bi_01 (Nat.beq (ga sa x) (pl (gb sb w) 2) && !Nat.beq (off D sb sa w x) 0)).2
                have := Int.mul_nonneg (bi_nonneg (LA D sa x x)) (bi_nonneg (Nat.beq (gb sb w) (pl (ga sa x) 1) && !Nat.beq (off D sb sa w x) 0))
                rw [bi_true (decide_eq_true rfl)]; omega
              · rw [e2, e1, jw, pp.2.2.2, pp.1, Nat.beq_refl, Nat.beq_refl, bi_true (p := true) rfl, Int.one_mul]
                have := bi_nonneg (decide (s = x)); omega
              · have := ex_su (P := fun y => LA D sa s y) e2
                have := h.ls
                unfold rg at this; omega
            · rw [jw, pp.2.2.2, beq_ne e1, Bool.false_and, bi_false (p := false) rfl]
              exact Int.add_nonneg (bi_nonneg _) (Int.mul_nonneg (bi_nonneg _) (bi_nonneg _))
          rw [su_eq1] at k
          have := wt3_nonneg (0 - (rho (gb sb) (ga sa) (off D sb sa) z + rho' (gb sb) (ga sa) (off D sb sa) z) + lam' (gb sb) (ga sa) (off D sb sa) w) (-2 + rho (gb sb) (ga sa) (off D sb sa) z + lam (gb sb) (ga sa) (off D sb sa) w)
            (0 - (lam' (gb sb) (ga sa) (off D sb sa) w + lam (gb sb) (ga sa) (off D sb sa) w) + rho' (gb sb) (ga sa) (off D sb sa) z)
          omega
        · omega
    have k := su_le key
    rw [su_smul, su_add, su_smul] at k
    have k1 := su_ge (F := fun v => su fun w => bi (LB D sb v w) * (bi (Nat.beq (gb sb v) (pl c 2)) * XB D sb sa a v w)) (fun v => su_nonneg fun w => Int.mul_nonneg (bi_nonneg _) (Int.mul_nonneg (bi_nonneg _) (XB_nonneg _ _))) z
    have k2 := sxb_le (b := b) hN (pl_lt c 2)
    have k3 : (su fun w => su fun t => bi (LA D sa t s) * bi (Nat.beq (gb sb w) (pl (ga sa t) 1) && !Nat.beq (off D sb sa w t) 0)) = su fun t => bi (LA D sa t s) * yr (gb sb) (ga sa) (off D sb sa) t := by
      rw [su_comm fun w t => bi (LA D sa t s) * bi (Nat.beq (gb sb w) (pl (ga sa t) 1) && !Nat.beq (off D sb sa w t) 0)]
      exact su_congr fun t => su_smul _ _
    have hE := h.hE
    unfold SXB at k2
    unfold rg
    omega
  · -- additional crossings
    have key : ∀ w, bi (LB D sb z w) ≤ (su fun s => su fun t => bi (SR D sb sa z w s t)) + bi (Nat.beq (gb sb w) (ga sa t) && !Nat.beq (off D sb sa w t) 0) := by
      intro w
      have n1 : 0 ≤ su fun s => su fun t => bi (SR D sb sa z w s t) := su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
      cases r : LB D sb z w
      · have := bi_nonneg (Nat.beq (gb sb w) (ga sa t) && !Nat.beq (off D sb sa w t) 0)
        rw [bi_false (p := false) rfl]; omega
      · have jw : gb sb w = ga sa t := (ob.grp z w r).symm.trans (jz.trans it.symm)
        rw [bi_true (p := true) rfl, jw, Nat.beq_refl]
        by_cases f : off D sb sa w t = 0
        · have k := su_ge2 (F := fun s t => bi (SR D sb sa z w s t)) (fun _ _ => bi_nonneg _) p t
          rw [bi_true (sr_true hM.few.hI r pt (h.hp.trans jz.symm) (it.trans jz.symm) (by rw [ft]; exact fun e => g e.symm) (by rw [ft, f]; decide))] at k
          have := bi_nonneg (true && !Nat.beq (off D sb sa w t) 0)
          omega
        · rw [beq_ne f, show bi (true && !false) = 1 from rfl]; omega
    have k := su_le key
    rw [su_add] at k
    have k1 := su_ge (F := fun v => su fun w => su fun s => su fun t => bi (SR D sb sa v w s t)) (fun v => su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _) z
    have k2 : 4 * (su fun v => su fun w => su fun s => su fun t => bi (SR D sb sa v w s t)) ≤ surplus D sb sa a b := sqr_le
    have k3 := su_ge (F := fun t => bi (LA D sa p t) * yl (gb sb) (ga sa) (off D sb sa) t) (fun t => Int.mul_nonneg (bi_nonneg _) (su_nonneg fun _ => bi_nonneg _)) t
    rw [pt, bi_true (p := true) rfl, Int.one_mul] at k3
    have hF := h.hF
    unfold yl at k3 hF
    unfold rg
    omega

/-- if `z` has a cell, only few vertices before `z` have a wrong edge to `A_{c+2}` -/
theorem Fine.before_cell (h : Fine C L a b D sb sa c μ τ β p s) {z : Fin n} {t : Fin m} (jz : gb sb z = pl c 2) (pt : LA D sa p t = true) (ft : off D sb sa z t = 2) :
    2 * (su fun v => bi (LB D sb v z && !decide (xr (gb sb) (ga sa) (off D sb sa) v = 0))) ≤ surplus D sb sa a b := by
  have hM := h.main
  have ob := ord_b (D := D) hM.few.near.rb
  have oa := ord_a (D := D) hM.few.near.ra
  have it : ga sa t = pl c 2 := (oa.grp p t pt).symm.trans h.hp
  have key : ∀ v, bi (LB D sb v z && !decide (xr (gb sb) (ga sa) (off D sb sa) v = 0)) ≤
      (su fun s => su fun t => bi (SR D sb sa v z s t)) + su fun x => bi (LA D sa p x) * bi (Nat.beq (gb sb v) (ga sa x) && !Nat.beq (off D sb sa v x) 0) := by
    intro v
    have n1 : 0 ≤ su fun s => su fun t => bi (SR D sb sa v z s t) := su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
    have nn : ∀ x, 0 ≤ bi (LA D sa p x) * bi (Nat.beq (gb sb v) (ga sa x) && !Nat.beq (off D sb sa v x) 0) := fun x => Int.mul_nonneg (bi_nonneg _) (bi_nonneg _)
    have n2 := su_nonneg nn
    cases r : LB D sb v z
    · rw [Bool.false_and, bi_false (p := false) rfl]; omega
    · by_cases g : xr (gb sb) (ga sa) (off D sb sa) v = 0
      · rw [decide_eq_true g, show bi (true && !true) = 0 from rfl]; omega
      · rw [decide_eq_false g, show bi (true && !false) = 1 from rfl]
        have jv : gb sb v = pl c 2 := (ob.grp v z r).trans jz
        -- a wrong edge that does not end at `p`
        have far : ∀ x, LA D sa p x = true → off D sb sa v x ≠ 0 → 1 ≤ su fun x => bi (LA D sa p x) * bi (Nat.beq (gb sb v) (ga sa x) && !Nat.beq (off D sb sa v x) 0) := fun x x1 x2 => by
          have k := su_ge nn x
          have e : bi (LA D sa p x) * bi (Nat.beq (gb sb v) (ga sa x) && !Nat.beq (off D sb sa v x) 0) = 1 := by
            rw [x1, jv, ← oa.grp p x x1, h.hp, Nat.beq_refl, beq_ne x2]; rfl
          rw [e] at k; exact k
        have g0 : 0 ≤ xr (gb sb) (ga sa) (off D sb sa) v := su_nonneg fun _ => bi_nonneg _
        obtain ⟨x, hx⟩ := su_exists (P := fun t => Nat.beq (ga sa t) (gb sb v) && !Nat.beq (off D sb sa v t) 0) (by unfold xr at g g0; omega)
        have hx := Bool.and_eq_true_iff.1 hx
        have x1 := beq_iff.1 hx.1
        have x2 := not_beq_iff.1 hx.2
        rcases oa.tot p x (h.hp.trans (jv.symm.trans x1.symm)) with e | e | e
        · subst e
          by_cases f : off D sb sa v t = 0
          · have k := su_ge2 (F := fun s t => bi (SR D sb sa v z s t)) (fun _ _ => bi_nonneg _) p t
            rw [bi_true (sr_true hM.few.hI r pt (h.hp.trans jv.symm) (it.trans jv.symm) (by rw [f]; exact fun e => x2 e.symm) (by rw [ft, f]; decide))] at k
            omega
          · have := far t pt f; omega
        · have := far x e x2; omega
        · have := ex_su (P := fun y => LA D sa y p) e
          have := h.lp
          unfold lf at this; omega
  have k := su_le key
  rw [su_add] at k
  have k1 : (su fun v => su fun s => su fun t => bi (SR D sb sa v z s t)) ≤ su fun v => su fun w => su fun s => su fun t => bi (SR D sb sa v w s t) :=
    su_le fun v => su_ge (F := fun w => su fun s => su fun t => bi (SR D sb sa v w s t)) (fun _ => su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _) z
  have k2 : 4 * (su fun v => su fun w => su fun s => su fun t => bi (SR D sb sa v w s t)) ≤ surplus D sb sa a b := sqr_le
  have k3 : (su fun v => su fun x => bi (LA D sa p x) * bi (Nat.beq (gb sb v) (ga sa x) && !Nat.beq (off D sb sa v x) 0)) = su fun x => bi (LA D sa p x) * yl (gb sb) (ga sa) (off D sb sa) x := by
    rw [su_comm fun v x => bi (LA D sa p x) * bi (Nat.beq (gb sb v) (ga sa x) && !Nat.beq (off D sb sa v x) 0)]
    exact su_congr fun x => su_smul _ _
  have hF := h.hF
  omega

/-- **If there is a cell, almost all vertices of `B_{c+2}` have exactly one wrong edge to the left neighbour**, with `f = 2`. -/
theorem Fine.cell_left (h : Fine C L a b D sb sa c μ τ β p s) {z : Fin n} {t : Fin m} (jz : gb sb z = pl c 2) (pt : LA D sa p t = true) (ft : off D sb sa z t = 2)
    {w : Fin n} (jw : gb sb w = pl c 2) (lw : 2 * surplus D sb sa a b + 2 ≤ lf (LB D sb) w) : lam (gb sb) (ga sa) (off D sb sa) w = 1 ∧ lam' (gb sb) (ga sa) (off D sb sa) w = 0 := by
  have hM := h.main
  have hN := hM.few.near
  have ob := ord_b (D := D) hN.rb
  have T0 := surplus_nonneg (D := D) (sb := sb) (sa := sa) (a := a) (b := b)
  have k1 := h.cell_late jz pt ft
  have k2 := h.before_cell jz pt ft
  -- pairs that cost something
  have k3 : 4 * (su fun v => bi (LB D sb v w && !decide (XB D sb sa a v w < 4))) ≤ SXB D sb sa a (pl c 2) := by
    rw [← su_smul]
    refine su_le fun v => ?_
    refine Int.le_trans ?_ (su_ge (F := fun w => bi (LB D sb v w) * (bi (Nat.beq (gb sb v) (pl c 2)) * XB D sb sa a v w)) (fun _ => Int.mul_nonneg (bi_nonneg _) (Int.mul_nonneg (bi_nonneg _) (XB_nonneg _ _))) w)
    cases r : LB D sb v w
    · rw [Bool.false_and, bi_false (p := false) rfl, Int.zero_mul]; decide
    · rw [bi_true (p := true) rfl, ob.grp v w r, jw, Nat.beq_refl, bi_true (p := true) rfl, Bool.true_and]
      by_cases g : XB D sb sa a v w < 4
      · have := XB_nonneg (D := D) (sb := sb) (sa := sa) (a := a) v w
        rw [decide_eq_true g, show bi (!true) = 0 from rfl]; omega
      · rw [decide_eq_false g, show bi (!false) = 1 from rfl]; omega
  have k4 := sxb_le (b := b) hN (pl_lt c 2)
  -- a good vertex before `w`
  have k5 : lf (LB D sb) w ≤ (su fun v => bi ((LB D sb v w && LB D sb v z) && (decide (xr (gb sb) (ga sa) (off D sb sa) v = 0) && decide (XB D sb sa a v w < 4)))) + ((su fun v => bi (decide (z = v))) + rg (LB D sb) z)
      + (su fun v => bi (LB D sb v z && !decide (xr (gb sb) (ga sa) (off D sb sa) v = 0))) + su fun v => bi (LB D sb v w && !decide (XB D sb sa a v w < 4)) := by
    unfold lf rg
    rw [← su_add, ← su_add, ← su_add, ← su_add]
    refine su_le fun v => ?_
    have n0 : ∀ q : Bool, 0 ≤ bi q := bi_nonneg
    cases r : LB D sb v w
    · have := n0 ((false && LB D sb v z) && (decide (xr (gb sb) (ga sa) (off D sb sa) v = 0) && decide (XB D sb sa a v w < 4)))
      have := n0 (decide (z = v))
      have := n0 (LB D sb z v)
      have := n0 (LB D sb v z && !decide (xr (gb sb) (ga sa) (off D sb sa) v = 0))
      have := n0 (false && !decide (XB D sb sa a v w < 4))
      rw [bi_false (p := false) rfl]; omega
    · rcases ob.tot v z ((ob.grp v w r).trans (jw.trans jz.symm)) with e | e | e
      · have := n0 ((true && LB D sb v z) && (decide (xr (gb sb) (ga sa) (off D sb sa) v = 0) && decide (XB D sb sa a v w < 4)))
        have := n0 (LB D sb z v)
        have := n0 (LB D sb v z && !decide (xr (gb sb) (ga sa) (off D sb sa) v = 0))
        have := n0 (true && !decide (XB D sb sa a v w < 4))
        rw [bi_true (decide_eq_true e.symm), bi_true (p := true) rfl]; omega
      · have := n0 (decide (z = v))
        have := n0 (LB D sb z v)
        rw [e]
        cases decide (xr (gb sb) (ga sa) (off D sb sa) v = 0) <;> cases decide (XB D sb sa a v w < 4) <;> simp only [bi_true (p := true) rfl, bi_false (p := false) rfl, Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false] <;> omega
      · have := n0 ((true && LB D sb v z) && (decide (xr (gb sb) (ga sa) (off D sb sa) v = 0) && decide (XB D sb sa a v w < 4)))
        have := n0 (decide (z = v))
        have := n0 (LB D sb v z && !decide (xr (gb sb) (ga sa) (off D sb sa) v = 0))
        have := n0 (true && !decide (XB D sb sa a v w < 4))
        rw [e, bi_true (p := true) rfl]; omega
  rw [su_eq1] at k5
  obtain ⟨v, hv⟩ := su_exists (P := fun v => (LB D sb v w && LB D sb v z) && (decide (xr (gb sb) (ga sa) (off D sb sa) v = 0) && decide (XB D sb sa a v w < 4))) (by omega)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨v1, _⟩, v2, v3⟩ := hv
  have ev := no_edges.1 v2
  have ew := edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) w
  rw [hM.XB2 v1 ((ob.grp v w v1).trans jw), ev.1, ev.2] at v3
  have := wt3_zero v3
  omega
/-- **If there is a cell, some vertex of `B_{c+2}` with many vertices after it has no wrong edge to the right neighbour.** -/
theorem Fine.free (h : Fine C L a b D sb sa c μ τ β p s) {z : Fin n} {t : Fin m} (jz : gb sb z = pl c 2) (pt : LA D sa p t = true) (ft : off D sb sa z t = 2) :
    ∃ v, gb sb v = pl c 2 ∧ 2 * surplus D sb sa a b + 2 ≤ rg (LB D sb) v ∧ xr (gb sb) (ga sa) (off D sb sa) v = 0 := by
  have hM := h.main
  have hN := hM.few.near
  have ob := ord_b (D := D) hN.rb
  have T0 := surplus_nonneg (D := D) (sb := sb) (sa := sa) (a := a) (b := b)
  have hT := h.hT
  have hab := h.hab
  have ha := h.ha
  have hbe := hM.hβ
  have k1 := h.cell_late jz pt ft
  have k2 := h.before_cell jz pt ft
  have sz := ob.size z
  rw [jz, hM.sizes.2.2.2.2.2] at sz
  have k3 := ob.rev.few_lt (pl c 2) (K := 2 * surplus D sb sa a b + 2) (by omega)
  have k3 : (su fun v => bi (Nat.beq (gb sb v) (pl c 2) && decide (rg (LB D sb) v < 2 * surplus D sb sa a b + 2))) ≤ 2 * (2 * surplus D sb sa a b + 2) := k3
  have k4 : lf (LB D sb) z ≤ (su fun v => bi (LB D sb v z && (decide (xr (gb sb) (ga sa) (off D sb sa) v = 0) && !decide (rg (LB D sb) v < 2 * surplus D sb sa a b + 2)))) +
      (su fun v => bi (LB D sb v z && !decide (xr (gb sb) (ga sa) (off D sb sa) v = 0))) + su fun v => bi (Nat.beq (gb sb v) (pl c 2) && decide (rg (LB D sb) v < 2 * surplus D sb sa a b + 2)) := by
    unfold lf
    rw [← su_add, ← su_add]
    refine su_le fun v => ?_
    cases r : LB D sb v z
    · have := bi_nonneg (Nat.beq (gb sb v) (pl c 2) && decide (rg (LB D sb) v < 2 * surplus D sb sa a b + 2))
      rw [Bool.false_and, Bool.false_and, bi_false (p := false) rfl]; omega
    · rw [(ob.grp v z r).trans jz, Nat.beq_refl]
      cases decide (xr (gb sb) (ga sa) (off D sb sa) v = 0) <;> cases decide (rg (LB D sb) v < 2 * surplus D sb sa a b + 2) <;> decide
  obtain ⟨v, hv⟩ := su_exists (P := fun v => LB D sb v z && (decide (xr (gb sb) (ga sa) (off D sb sa) v = 0) && !decide (rg (LB D sb) v < 2 * surplus D sb sa a b + 2))) (by omega)
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hv
  exact ⟨v, (ob.grp v z hv.1).trans jz, by omega, hv.2.1⟩

theorem word_cell (r r' : Int) : wt3 (0 - (r + r') + 0) (-2 + r + 1) (0 - (0 + 1) + r') = (r * r + r * r' + r' * r' - r - r') * 4 := by unfold wt3; grind
/-- **What the cells cost.** `N` is the number of cells. -/
theorem Fine.cells_cost (h : Fine C L a b D sb sa c μ τ β p s) {N : Int} (hN : N = su fun t => bi (LA D sa p t) * sig (gb sb) (ga sa) (off D sb sa) t) :
    2 * ((1 + (β - τ)) * (N * (N + 1))) ≤ SXA D sb sa b (pl c 2) + SXB D sb sa a (pl c 2) + 4 * SQR D sb sa (pl c 2) := by
  have hM := h.main
  have hC := hM.few.near
  have ob := ord_b (D := D) hC.rb
  have oa := ord_a (D := D) hC.ra
  have T0 := surplus_nonneg (D := D) (sb := sb) (sa := sa) (a := a) (b := b)
  have hT := h.hT
  have hab := h.hab
  have ha := h.ha
  have hbe := hM.hβ
  have tau := hM.hτ
  have hmu := hM.hμ
  -- the number of edges at one vertex
  have y2 : ∀ t, ga sa t = pl c 2 → eda (gb sb) (ga sa) (off D sb sa) (pl c 2) (pl c 2) 2 t = sig (gb sb) (ga sa) (off D sb sa) t := fun t ht => su_congr fun v => by
    unfold ed; rw [ht, Nat.beq_refl, Bool.true_and]
  have y1 : ∀ t, ga sa t = pl c 2 → eda (gb sb) (ga sa) (off D sb sa) (pl c 2) (pl c 2) 1 t = sig' (gb sb) (ga sa) (off D sb sa) t := fun t ht => su_congr fun v => by
    unfold ed; rw [ht, Nat.beq_refl, Bool.true_and]
  have y0 : ∀ t, ga sa t ≠ pl c 2 → eda (gb sb) (ga sa) (off D sb sa) (pl c 2) (pl c 2) 2 t = 0 := fun t ht => su_zero fun v => ed_grp (Or.inr ht)
  have x1 : ∀ v, gb sb v = pl c 2 → edb (gb sb) (ga sa) (off D sb sa) (pl c 2) (pl c 2) 1 v = rho (gb sb) (ga sa) (off D sb sa) v := fun v hv => su_congr fun t => by
    unfold ed; rw [hv, Nat.beq_refl, Bool.true_and]
  have x2 : ∀ v, gb sb v = pl c 2 → edb (gb sb) (ga sa) (off D sb sa) (pl c 2) (pl c 2) 2 v = rho' (gb sb) (ga sa) (off D sb sa) v := fun v hv => su_congr fun t => by
    unfold ed; rw [hv, Nat.beq_refl, Bool.true_and]
  -- the number of cells
  have eN : su (cel (gb sb) (ga sa) (off D sb sa) (pl c 2) (pl c 2) p) = N := by
    rw [hN]
    unfold cel
    rw [show (su fun v => su fun t => bi (!decide (p = t)) * ed (gb sb) (ga sa) (off D sb sa) (pl c 2) (pl c 2) 2 v t) = su fun t => su fun v => bi (!decide (p = t)) * ed (gb sb) (ga sa) (off D sb sa) (pl c 2) (pl c 2) 2 v t from su_comm _]
    refine su_congr fun t => ?_
    rw [su_smul]
    show bi (!decide (p = t)) * eda (gb sb) (ga sa) (off D sb sa) (pl c 2) (pl c 2) 2 t = _
    by_cases it : ga sa t = pl c 2
    · rw [y2 t it]
      rcases oa.tot p t (h.hp.trans it.symm) with e | e | e
      · subst e; rw [oa.irr, decide_eq_true rfl]; rfl
      · have g : p ≠ t := fun g => by rw [g, oa.irr] at e; exact Bool.noConfusion e
        rw [e, decide_eq_false g]; rfl
      · have := ex_su (P := fun y => LA D sa y p) e
        have := h.lp
        unfold lf at this; omega
    · rw [y0 t it, Int.mul_zero]
      cases e : LA D sa p t
      · exact (Int.zero_mul _).symm
      · exact absurd ((oa.grp p t e).symm.trans h.hp) it
  -- a vertex with a cell
  have cell : ∀ v, 1 ≤ cel (gb sb) (ga sa) (off D sb sa) (pl c 2) (pl c 2) p v → ∃ t, LA D sa p t = true ∧ off D sb sa v t = 2 := fun v hv => by
    have e : cel (gb sb) (ga sa) (off D sb sa) (pl c 2) (pl c 2) p v = su fun t => bi (!decide (p = t) && (Nat.beq (gb sb v) (pl c 2) && (Nat.beq (ga sa t) (pl c 2) && Nat.beq (off D sb sa v t) 2))) := su_congr fun t => (bi_and _ _).symm
    rw [e] at hv
    obtain ⟨t, ht⟩ := su_exists hv
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff] at ht
    refine ⟨t, ?_, ht.2.2.2⟩
    rcases oa.tot p t (h.hp.trans ht.2.2.1.symm) with e | e | e
    · exact absurd e ht.1
    · exact e
    · have := ex_su (P := fun y => LA D sa y p) e
      have := h.lp
      unfold lf at this; omega
  have k := cells ob oa (off_lt D sb sa) h.lp h.hp (j := pl c 2) (θ := β - τ) (by omega) (fun v w => XB D sb sa a v w / 4) (fun v w _ _ => Int.ediv_nonneg (XB_nonneg v w) (by decide)) fun v w r jv cv cw => by
    obtain ⟨t, t1, t2⟩ := cell v cv
    have k1 := h.cell_late jv t1 t2
    have sz := ob.size v
    rw [jv, hM.sizes.2.2.2.2.2] at sz
    have k2 := ob.lf_lt r
    have k3 := h.cell_left jv t1 t2 ((ob.grp v w r).symm.trans jv) (by omega)
    rw [x1 v jv, x2 v jv, Int.le_ediv_iff_mul_le (by decide), hM.XB2 r jv, k3.1, k3.2, word_cell]
    exact Int.le_refl _
  rw [eN] at k
  -- the words of the first part
  have a1 : 4 * (su fun t => lf (LA D sa) t * (eda (gb sb) (ga sa) (off D sb sa) (pl c 2) (pl c 2) 2 t * eda (gb sb) (ga sa) (off D sb sa) (pl c 2) (pl c 2) 2 t
      + eda (gb sb) (ga sa) (off D sb sa) (pl c 2) (pl c 2) 2 t * eda (gb sb) (ga sa) (off D sb sa) (pl c 2) (pl c 2) 1 t + (β - τ) * eda (gb sb) (ga sa) (off D sb sa) (pl c 2) (pl c 2) 2 t)) ≤ SXA D sb sa b (pl c 2) := by
    have e : SXA D sb sa b (pl c 2) = su fun t => su fun s => bi (LA D sa s t) * (bi (Nat.beq (ga sa s) (pl c 2)) * XA D sb sa b s t) := su_comm _
    have nn : ∀ s t, 0 ≤ bi (LA D sa s t) * (bi (Nat.beq (ga sa s) (pl c 2)) * XA D sb sa b s t) := fun s t => Int.mul_nonneg (bi_nonneg _) (Int.mul_nonneg (bi_nonneg _) (XA_nonneg _ _))
    have le := sxa_le hC (pl_lt c 2)
    rw [e] at le ⊢
    rw [← su_smul]
    refine su_le fun t => ?_
    by_cases it : ga sa t = pl c 2
    · rw [y2 t it, y1 t it]
      have ey := edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) t
      have q := h.main.clean_before (by omega) it
      rw [(hM.no_unclean h.hL ha hab hT).1] at q
      have g := su_ge (F := fun t => su fun s => bi (LA D sa s t) * (bi (Nat.beq (ga sa s) (pl c 2)) * XA D sb sa b s t)) (fun t => su_nonneg fun s => nn s t) t
      have p1 := Int.mul_nonneg ey.2.2.1 ey.2.2.2
      have p2 := Int.mul_nonneg (by omega : 0 ≤ β - τ) ey.2.2.1
      have p3 := mul_self_nonneg (sig (gb sb) (ga sa) (off D sb sa) t)
      have k1 : (su fun s => bi (LA D sa s t) * bi (decide (yr (gb sb) (ga sa) (off D sb sa) s = 0))) * (4 * (sig (gb sb) (ga sa) (off D sb sa) t * sig (gb sb) (ga sa) (off D sb sa) t
          + sig (gb sb) (ga sa) (off D sb sa) t * sig' (gb sb) (ga sa) (off D sb sa) t + (β - τ) * sig (gb sb) (ga sa) (off D sb sa) t)) ≤ su fun s => bi (LA D sa s t) * (bi (Nat.beq (ga sa s) (pl c 2)) * XA D sb sa b s t) := by
        rw [← su_smul']
        refine su_le fun s => ?_
        rw [Int.mul_assoc]
        refine bi_mul_le fun r => ?_
        have js := (oa.grp s t r).trans it
        rw [js, Nat.beq_refl, bi_true (p := true) rfl, Int.one_mul]
        by_cases f : yr (gb sb) (ga sa) (off D sb sa) s = 0
        · have p4 := mul_self_nonneg (sig' (gb sb) (ga sa) (off D sb sa) t)
          have p5 := Int.mul_nonneg (by omega : 0 ≤ β - μ) ey.2.2.2
          rw [decide_eq_true f, bi_true (p := true) rfl, Int.one_mul, hM.XA_clean r js f]; omega
        · rw [decide_eq_false f, bi_false (p := false) rfl, Int.zero_mul]; exact XA_nonneg _ _
      generalize (su fun s => bi (LA D sa s t) * bi (decide (yr (gb sb) (ga sa) (off D sb sa) s = 0))) = Q at q k1
      generalize (su fun s => bi (LA D sa s t) * (bi (Nat.beq (ga sa s) (pl c 2)) * XA D sb sa b s t)) = S at k1 g ⊢
      generalize sig' (gb sb) (ga sa) (off D sb sa) t = y' at *
      rcases (by omega : sig (gb sb) (ga sa) (off D sb sa) t = 0 ∨ 1 ≤ sig (gb sb) (ga sa) (off D sb sa) t) with f | f
      · rw [f] at k1 ⊢
        simp only [Int.zero_mul, Int.mul_zero, Int.add_zero] at k1 ⊢
        exact k1
      · generalize sig (gb sb) (ga sa) (off D sb sa) t = y at *
        have p6 := Int.mul_le_mul_of_nonneg_right f (by omega : 0 ≤ y)
        rcases q with q | q
        · have := Int.mul_le_mul_of_nonneg_right (by omega : lf (LA D sa) t ≤ Q) (by omega : 0 ≤ 4 * (y * y + y * y' + (β - τ) * y))
          grind
        · exfalso
          have := Int.mul_le_mul_of_nonneg_left (by omega : 4 ≤ 4 * (y * y + y * y' + (β - τ) * y)) (by omega : 0 ≤ Q)
          omega
    · rw [y0 t it]
      have := su_nonneg fun s => nn s t
      simp only [Int.zero_mul, Int.mul_zero, Int.add_zero]
      exact this
  -- the words of the second part
  have a2 : 4 * (su fun v => su fun w => bi (LB D sb v w && Nat.beq (gb sb v) (pl c 2)) * (XB D sb sa a v w / 4)) ≤ SXB D sb sa a (pl c 2) := by
    unfold SXB
    rw [← su_smul]
    refine su_le fun v => ?_
    rw [← su_smul]
    refine su_le fun w => ?_
    rw [bi_and, Int.mul_assoc, Int.mul_left_comm]
    refine bi_mul_le fun _ => ?_
    rw [Int.mul_left_comm]
    exact bi_mul_le fun _ => Int.mul_ediv_self_le (by decide)
  -- the additional crossings
  have a3 : (Q4 fun v w s t => bi (LB D sb v w && Nat.beq (gb sb v) (pl c 2)) * (bi (LA D sa s t && Nat.beq (ga sa s) (pl c 2)) * skw (off D sb sa v s) (off D sb sa v t) (off D sb sa w t))) ≤ SQR D sb sa (pl c 2) := by
    refine su_le fun v => su_le fun w => su_le fun s => su_le fun t => ?_
    dsimp only
    have n0 : 0 ≤ bi (Nat.beq (gb sb v) (pl c 2)) * (bi (SR D sb sa v w s t) + bi (SR2 D sb sa v w s t)) := Int.mul_nonneg (bi_nonneg _) (Int.add_nonneg (bi_nonneg _) (bi_nonneg _))
    cases r1 : LB D sb v w
    · rw [Bool.false_and, bi_false (p := false) rfl, Int.zero_mul]; exact n0
    · cases r2 : Nat.beq (gb sb v) (pl c 2)
      · rw [Bool.and_false, bi_false (p := false) rfl, Int.zero_mul, Int.zero_mul]; exact Int.le_refl _
      · cases r3 : LA D sa s t
        · rw [Bool.false_and, bi_false (p := false) rfl, Int.zero_mul, Int.mul_zero]; rw [r2] at n0; exact n0
        · cases r4 : Nat.beq (ga sa s) (pl c 2)
          · rw [Bool.and_false, bi_false (p := false) rfl, Int.zero_mul, Int.mul_zero]; rw [r2] at n0; exact n0
          · have j1 := beq_iff.1 r2
            have j2 := beq_iff.1 r4
            have j3 := (oa.grp s t r3).symm.trans j2
            have e1 : SR D sb sa v w s t = slk (off D sb sa v t) (off D sb sa v s) (off D sb sa w t) := by
              unfold SR nR
              rw [nov_false hM.few.hI, r1, r3, j1, j2, j3, Nat.beq_refl]; rfl
            unfold SR2
            rw [e1, Bool.and_true, bi_true (p := true) rfl, Int.one_mul, Int.one_mul, Int.one_mul]
            exact Int.le_refl _
  omega
end
end BookCrossing.Stable
