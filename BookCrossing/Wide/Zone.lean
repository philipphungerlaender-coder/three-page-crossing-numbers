import BookCrossing.Wide.Rows
import BookCrossing.Wide.Typical
/-!
# The vertices of `B_{c+2}` with exactly one wrong edge to the left neighbour

A cell is a wrong edge with `f = 2` between `B_{c+2}` and a vertex of `A_{c+2}` after `p`. The vertices in `zone` are the only ones for which cells can pay. The pairs of these vertices pay for the pairs of cells in the same row or column (`Cor.pz_ge`).
There are also lower bounds for the words of the groups `A_c` and `A_{c+2}` (`Cor.sxa_ge`, `Cor.sxa_two`).
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int} {p s : Fin m}
/-- what the words of `t` and the vertices before `t` cost -/
def AA (b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (t : Fin m) : Int := su fun s => bi (LA D sa s t) * XA D sb sa b s t
theorem AA_nonneg (t : Fin m) : 0 ≤ AA b D sb sa t := su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (XA_nonneg _ _)
theorem AA_sum (h : Close L a b D sb sa) (j : Nat) : (su fun t => bi (Nat.beq (ga sa t) j) * AA b D sb sa t) = SXA D sb sa b j := by
  have oa := ord_a (D := D) h.ra
  unfold SXA AA
  rw [su_comm fun s t => bi (LA D sa s t) * (bi (Nat.beq (ga sa s) j) * XA D sb sa b s t)]
  refine su_congr fun t => ?_
  rw [← su_smul]
  refine su_congr fun s => ?_
  rw [Int.mul_left_comm]
  exact bi_mul_congr fun r => by rw [oa.grp s t r]

/-- the vertices after `p` belong to the same group -/
theorem Cor.grp_after (h : Cor R L a b D sb sa c μ τ β p s) {t : Fin m} (r : LA D sa p t = true) : ga sa t = pl c 2 := ((ord_a (D := D) h.near.ra).grp p t r).symm.trans h.hp
/-- the vertices of `B_{c+2}` with exactly one wrong edge to the left neighbour, with `f = 2` -/
def zone (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (c : Nat) (v : Fin n) : Bool := Nat.beq (gb sb v) (pl c 2) && (decide (lam (gb sb) (ga sa) (off D sb sa) v = 1) && decide (lam' (gb sb) (ga sa) (off D sb sa) v = 0))
theorem zone_iff {v : Fin n} : zone D sb sa c v = true ↔ gb sb v = pl c 2 ∧ lam (gb sb) (ga sa) (off D sb sa) v = 1 ∧ lam' (gb sb) (ga sa) (off D sb sa) v = 0 := by
  unfold zone; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff]
/-- the words of two vertices in `zone` -/
theorem Cor.XB_zone (h : Cor R L a b D sb sa c μ τ β p s) {v w : Fin n} (r : LB D sb v w = true) (zv : zone D sb sa c v = true) (zw : zone D sb sa c w = true) :
    XB D sb sa a v w = (rho (gb sb) (ga sa) (off D sb sa) v * rho (gb sb) (ga sa) (off D sb sa) v + rho (gb sb) (ga sa) (off D sb sa) v * rho' (gb sb) (ga sa) (off D sb sa) v
      + rho' (gb sb) (ga sa) (off D sb sa) v * rho' (gb sb) (ga sa) (off D sb sa) v - rho (gb sb) (ga sa) (off D sb sa) v - rho' (gb sb) (ga sa) (off D sb sa) v) * 4 := by
  have zv := zone_iff.1 zv
  have zw := zone_iff.1 zw
  rw [h.XB2 r zv.1, zw.2.1, zw.2.2, word_cell]
/-- an additional crossing in terms of the pages -/
theorem Cor.sr_eq (h : Cor R L a b D sb sa c μ τ β p s) {v w : Fin n} (hv : ∀ t, IV D sb sa v t = false) (hw : ∀ t, IV D sb sa w t = false) {s t : Fin m} (r1 : LB D sb v w = true) (r3 : LA D sa s t = true) (j1 : gb sb v = pl c 2) (j2 : ga sa s = pl c 2) :
    SR D sb sa v w s t = slk (off D sb sa v t) (off D sb sa v s) (off D sb sa w t) := by
  have j3 := ((ord_a (D := D) h.near.ra).grp s t r3).symm.trans j2
  unfold SR nR
  rw [nov_two hv hw, r1, r3, j1, j2, j3, Nat.beq_refl]; rfl
/-- the words of the vertices of `A_{c+2}` -/
theorem Cor.XA2 (h : Cor R L a b D sb sa c μ τ β p s) {s t : Fin m} (r : LA D sa s t = true) (js : ga sa s = pl c 2) : XA D sb sa b s t =
    wt3 (-β - (sig' (gb sb) (ga sa) (off D sb sa) t + sig (gb sb) (ga sa) (off D sb sa) t) + mu' (gb sb) (ga sa) (off D sb sa) s)
      (-μ - (mu (gb sb) (ga sa) (off D sb sa) s + mu' (gb sb) (ga sa) (off D sb sa) s) + sig' (gb sb) (ga sa) (off D sb sa) t)
      (-τ + mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t) := by
  have pp := pl_12 h.hc
  rw [h.near.XA_eq r, js, pp.2.2.1, pp.2.2.2, h.u0, h.u1, h.u2]
/-- the first word pays for the cells of `t` in any case -/
theorem Cor.XA_low (h : Cor R L a b D sb sa c μ τ β p s) {s t : Fin m} (r : LA D sa s t = true) (js : ga sa s = pl c 2) :
    2 * (pos (sig (gb sb) (ga sa) (off D sb sa) t - τ) * (pos (sig (gb sb) (ga sa) (off D sb sa) t - τ) + 1)) ≤ XA D sb sa b s t := by
  rw [h.XA2 r js]
  have k := pos_part (e := -τ) (x := mu (gb sb) (ga sa) (off D sb sa) s) (y := sig (gb sb) (ga sa) (off D sb sa) t) (edges_a s).1
  have e : -τ + sig (gb sb) (ga sa) (off D sb sa) t = sig (gb sb) (ga sa) (off D sb sa) t - τ := by omega
  rw [e] at k
  have n1 := mul_succ_nonneg (-β - (sig' (gb sb) (ga sa) (off D sb sa) t + sig (gb sb) (ga sa) (off D sb sa) t) + mu' (gb sb) (ga sa) (off D sb sa) s)
  have n2 := mul_succ_nonneg (-μ - (mu (gb sb) (ga sa) (off D sb sa) s + mu' (gb sb) (ga sa) (off D sb sa) s) + sig' (gb sb) (ga sa) (off D sb sa) t)
  unfold wt3; omega
/-- the cells in `z` are some of the wrong edges -/
theorem rowc_le {z : Fin n → Bool} {j : Nat} (hz : ∀ v, z v = true → gb sb v = j) {t : Fin m} (it : ga sa t = j) :
    rowc z (off D sb sa) 2 t ≤ sig (gb sb) (ga sa) (off D sb sa) t ∧ rowc z (off D sb sa) 1 t ≤ sig' (gb sb) (ga sa) (off D sb sa) t := by
  refine ⟨su_le fun v => bi_le fun q => ?_, su_le fun v => bi_le fun q => ?_⟩ <;>
    (have q := Bool.and_eq_true_iff.1 q; exact Bool.and_eq_true_iff.2 ⟨beq_iff.2 ((hz v q.1).trans it.symm), q.2⟩)
/-- the additional crossings of two vertices of `B_{c+2}` -/
def SRW (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (v w : Fin n) : Int := su fun s => su fun t => bi (SR D sb sa v w s t) + bi (SR2 D sb sa v w s t)
theorem SRW_nonneg (v w : Fin n) : 0 ≤ SRW D sb sa v w := su_nonneg fun _ => su_nonneg fun _ => Int.add_nonneg (bi_nonneg _) (bi_nonneg _)
/-- what the pairs of vertices in `z` cost -/
def PZ (a : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (z : Fin n → Bool) : Int := su fun v => su fun w => bi (LB D sb v w && (z v && z w)) * (XB D sb sa a v w + 4 * SRW D sb sa v w)
/-- **The pairs of vertices of a part `z` of `zone`** pay for the pairs of cells in the rows `kp`. -/
theorem Cor.pz_ge (h : Cor R L a b D sb sa c μ τ β p s) {z : Fin n → Bool} (hz : ∀ v, z v = true → zone D sb sa c v = true ∧ ∀ t, IV D sb sa v t = false) {kp : Fin m → Bool} (hk : ∀ t, kp t = true → ga sa t = pl c 2) :
    4 * (su fun s => su fun t => bi (LA D sa s t && (kp s && kp t)) * ZZ (LB D sb) z (off D sb sa) s t) ≤ PZ a D sb sa z := by
  have oa := ord_a (D := D) h.near.ra
  refine Int.le_trans (Int.mul_le_mul_of_nonneg_left (rows_cost (J := gb sb) (j := pl c 2) (Rb := LB D sb) oa (fun v r => (zone_iff.1 (hz v r).1).1) (off_lt D sb sa) hk) (by decide)) ?_
  unfold PZ
  rw [← su_smul]
  refine su_le fun v => ?_
  rw [← su_smul]
  refine su_le fun w => ?_
  rw [Int.mul_left_comm]
  refine bi_mul_le fun r => ?_
  simp only [Bool.and_eq_true] at r
  obtain ⟨zv, iv⟩ := hz v r.2.1
  obtain ⟨zw, iw⟩ := hz w r.2.2
  have jv := (zone_iff.1 zv).1
  have e1 : ∀ x, edb (gb sb) (ga sa) (off D sb sa) (pl c 2) (pl c 2) x v = su fun t => bi (Nat.beq (ga sa t) (gb sb v) && Nat.beq (off D sb sa v t) x) := fun x => su_congr fun t => by
    unfold ed; rw [jv, Nat.beq_refl, Bool.true_and]
  have e2 : (su fun s => su fun t => bi (LA D sa s t && Nat.beq (ga sa s) (pl c 2)) * skw (off D sb sa v s) (off D sb sa v t) (off D sb sa w t)) ≤ SRW D sb sa v w := by
    unfold SRW
    refine su_le fun s => su_le fun t => ?_
    cases q : (LA D sa s t && Nat.beq (ga sa s) (pl c 2))
    · rw [bi_false (p := false) rfl, Int.zero_mul]; exact Int.add_nonneg (bi_nonneg _) (bi_nonneg _)
    · have q := Bool.and_eq_true_iff.1 q
      unfold SR2
      rw [h.sr_eq iv iw r.1 q.1 jv (beq_iff.1 q.2), bi_true (p := true) rfl, Int.one_mul]
      exact Int.le_refl _
  rw [h.XB_zone r.1 zv zw, e1, e1]
  have e3 : (su fun t => bi (Nat.beq (ga sa t) (gb sb v) && Nat.beq (off D sb sa v t) 1)) = rho (gb sb) (ga sa) (off D sb sa) v := rfl
  have e4 : (su fun t => bi (Nat.beq (ga sa t) (gb sb v) && Nat.beq (off D sb sa v t) 2)) = rho' (gb sb) (ga sa) (off D sb sa) v := rfl
  rw [e3, e4]
  omega
/-- the words of the vertices of `A_c` if `B_{c+2}` has more than `b` vertices -/
theorem Cor.sxa_ge (h : Cor R L a b D sb sa c μ τ β p s) : pos (-β) * (pos (-β) + 1) * ((a - 2) * (a - 3)) ≤ SXA D sb sa b c := by
  have oa := ord_a (D := D) h.near.ra
  have pr := pairs_in oa (fun s => Nat.beq (ga sa s) c) c fun s r => beq_iff.1 r
  have e : (su fun s => bi (Nat.beq (ga sa s) c)) = a - 2 := h.sizes.1
  rw [e] at pr
  have k : (su fun s => su fun t => bi (LA D sa s t) * bi (Nat.beq (ga sa s) c && Nat.beq (ga sa t) c)) * (2 * (pos (-β) * (pos (-β) + 1))) ≤ SXA D sb sa b c := by
    unfold SXA
    rw [← su_smul']
    refine su_le fun s => ?_
    rw [← su_smul']
    refine su_le fun t => ?_
    rw [Int.mul_assoc]
    refine bi_mul_le fun r => ?_
    cases q : Nat.beq (ga sa s) c
    · rw [Bool.false_and, bi_false (p := false) rfl, Int.zero_mul, Int.zero_mul]; exact Int.le_refl _
    · have js := beq_iff.1 q
      rw [← oa.grp s t r, q, show bi (true && true) = 1 from rfl, bi_true (p := true) rfl, Int.one_mul, Int.one_mul, h.near.XA_eq r, js, h.u2]
      have es := edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) s
      have et := edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) t
      have k := pos_part (e := -β) (x := mu (gb sb) (ga sa) (off D sb sa) s) (y := sig (gb sb) (ga sa) (off D sb sa) t) es.1
      have k1 := Int.mul_le_mul (by unfold pos; omega : pos (-β) ≤ pos (-β + sig (gb sb) (ga sa) (off D sb sa) t)) (by unfold pos; omega : pos (-β) + 1 ≤ pos (-β + sig (gb sb) (ga sa) (off D sb sa) t) + 1) (by have := pos_nonneg (-β); omega) (pos_nonneg _)
      have n1 := mul_succ_nonneg (dev (gb sb) b c - (sig' (gb sb) (ga sa) (off D sb sa) t + sig (gb sb) (ga sa) (off D sb sa) t) + mu' (gb sb) (ga sa) (off D sb sa) s)
      have n2 := mul_succ_nonneg (dev (gb sb) b (pl c 1) - (mu (gb sb) (ga sa) (off D sb sa) s + mu' (gb sb) (ga sa) (off D sb sa) s) + sig' (gb sb) (ga sa) (off D sb sa) t)
      unfold wt3
      omega
  generalize (su fun s => su fun t => bi (LA D sa s t) * bi (Nat.beq (ga sa s) c && Nat.beq (ga sa t) c)) = P at *
  have e2 : ((a : Int) - 2) * (a - 3) = 2 * P := by
    have : ((a : Int) - 2) * (a - 3) = (a - 2) * (a - 2) - (a - 2) := by grind
    omega
  rw [e2]
  refine Int.le_trans (Int.le_of_eq ?_) k
  grind
/-- the words of the vertices of `A_{c+2}` if `B_{c+1}` has more than `b` vertices -/
theorem Cor.sxa_two (h : Cor R L a b D sb sa c μ τ β p s) : pos (-τ) * (pos (-τ) + 1) * (a * (a - 1)) ≤ SXA D sb sa b (pl c 2) := by
  have oa := ord_a (D := D) h.near.ra
  have pr := pairs_in oa (fun s => Nat.beq (ga sa s) (pl c 2)) (pl c 2) fun s r => beq_iff.1 r
  have e : (su fun s => bi (Nat.beq (ga sa s) (pl c 2))) = a := h.sizes.2.2.1
  rw [e] at pr
  have k : (su fun s => su fun t => bi (LA D sa s t) * bi (Nat.beq (ga sa s) (pl c 2) && Nat.beq (ga sa t) (pl c 2))) * (2 * (pos (-τ) * (pos (-τ) + 1))) ≤ SXA D sb sa b (pl c 2) := by
    unfold SXA
    rw [← su_smul']
    refine su_le fun s => ?_
    rw [← su_smul']
    refine su_le fun t => ?_
    rw [Int.mul_assoc]
    refine bi_mul_le fun r => ?_
    cases q : Nat.beq (ga sa s) (pl c 2)
    · rw [Bool.false_and, bi_false (p := false) rfl, Int.zero_mul, Int.zero_mul]; exact Int.le_refl _
    · have js := beq_iff.1 q
      rw [← oa.grp s t r, q, show bi (true && true) = 1 from rfl, bi_true (p := true) rfl, Int.one_mul, Int.one_mul, h.XA2 r js]
      have es := edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) s
      have et := edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) t
      have k := pos_part (e := -τ) (x := mu (gb sb) (ga sa) (off D sb sa) s) (y := sig (gb sb) (ga sa) (off D sb sa) t) es.1
      have k1 := Int.mul_le_mul (by unfold pos; omega : pos (-τ) ≤ pos (-τ + sig (gb sb) (ga sa) (off D sb sa) t)) (by unfold pos; omega : pos (-τ) + 1 ≤ pos (-τ + sig (gb sb) (ga sa) (off D sb sa) t) + 1) (by have := pos_nonneg (-τ); omega) (pos_nonneg _)
      have n1 := mul_succ_nonneg (-β - (sig' (gb sb) (ga sa) (off D sb sa) t + sig (gb sb) (ga sa) (off D sb sa) t) + mu' (gb sb) (ga sa) (off D sb sa) s)
      have n2 := mul_succ_nonneg (-μ - (mu (gb sb) (ga sa) (off D sb sa) s + mu' (gb sb) (ga sa) (off D sb sa) s) + sig' (gb sb) (ga sa) (off D sb sa) t)
      unfold wt3
      omega
  generalize (su fun s => su fun t => bi (LA D sa s t) * bi (Nat.beq (ga sa s) (pl c 2) && Nat.beq (ga sa t) (pl c 2))) = P at *
  have e2 : (a : Int) * (a - 1) = 2 * P := by
    have : (a : Int) * (a - 1) = a * a - a := by grind
    omega
  rw [e2]
  refine Int.le_trans (Int.le_of_eq ?_) k
  grind
end
end BookCrossing.Stable
