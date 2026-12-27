import BookCrossing.Exact.Mirror
import BookCrossing.Lower.Parts
/-!
# The mirror image exchanges the two sides
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- the kinds of edges in the mirror image -/
theorem mir_kinds : ∀ j i g : Fin 3,
    ((Nat.beq (2 - i.val) ((3 - j.val) % 3) && Nat.beq ((3 - g.val) % 3) 1) = (Nat.beq i.val (pl j.val 2) && Nat.beq g.val 2)) ∧
    ((Nat.beq (2 - i.val) ((3 - j.val) % 3) && Nat.beq ((3 - g.val) % 3) 2) = (Nat.beq i.val (pl j.val 2) && Nat.beq g.val 1)) ∧
    ((Nat.beq (2 - i.val) ((3 - j.val) % 3) && !Nat.beq ((3 - g.val) % 3) 0) = (Nat.beq i.val (pl j.val 2) && !Nat.beq g.val 0)) ∧
    ((Nat.beq (2 - i.val) (pl ((3 - j.val) % 3) 2) && Nat.beq ((3 - g.val) % 3) 1) = (Nat.beq i.val j.val && Nat.beq g.val 2)) ∧
    ((Nat.beq (2 - i.val) (pl ((3 - j.val) % 3) 2) && Nat.beq ((3 - g.val) % 3) 2) = (Nat.beq i.val j.val && Nat.beq g.val 1)) ∧
    ((Nat.beq (2 - i.val) (pl ((3 - j.val) % 3) 2) && !Nat.beq ((3 - g.val) % 3) 0) = (Nat.beq i.val j.val && !Nat.beq g.val 0)) ∧
    ((Nat.beq (2 - i.val) (pl ((3 - j.val) % 3) 1) && Nat.beq ((3 - g.val) % 3) 1) = (Nat.beq i.val (pl j.val 1) && Nat.beq g.val 2)) ∧
    ((Nat.beq (2 - i.val) (pl ((3 - j.val) % 3) 1) && Nat.beq ((3 - g.val) % 3) 2) = (Nat.beq i.val (pl j.val 1) && Nat.beq g.val 1)) := by decide +kernel
theorem mir_kinds_a : ∀ j i g : Fin 3,
    ((Nat.beq ((3 - j.val) % 3) (2 - i.val) && Nat.beq ((3 - g.val) % 3) 1) = (Nat.beq j.val (pl i.val 1) && Nat.beq g.val 2)) ∧
    ((Nat.beq ((3 - j.val) % 3) (2 - i.val) && Nat.beq ((3 - g.val) % 3) 2) = (Nat.beq j.val (pl i.val 1) && Nat.beq g.val 1)) ∧
    ((Nat.beq ((3 - j.val) % 3) (2 - i.val) && !Nat.beq ((3 - g.val) % 3) 0) = (Nat.beq j.val (pl i.val 1) && !Nat.beq g.val 0)) ∧
    ((Nat.beq ((3 - j.val) % 3) (pl (2 - i.val) 1) && Nat.beq ((3 - g.val) % 3) 1) = (Nat.beq j.val i.val && Nat.beq g.val 2)) ∧
    ((Nat.beq ((3 - j.val) % 3) (pl (2 - i.val) 1) && Nat.beq ((3 - g.val) % 3) 2) = (Nat.beq j.val i.val && Nat.beq g.val 1)) ∧
    ((Nat.beq ((3 - j.val) % 3) (pl (2 - i.val) 1) && !Nat.beq ((3 - g.val) % 3) 0) = (Nat.beq j.val i.val && !Nat.beq g.val 0)) := by decide +kernel
/-- the additional crossings of two neighbouring groups in the mirror image -/
theorem mir_slk : ∀ x y z : Fin 3, slk ((3 - x.val) % 3) ((3 - y.val) % 3) ((3 - z.val) % 3) = slk x.val z.val y.val := by decide +kernel
theorem mir_same : ∀ x y : Fin 3, Nat.beq ((3 - x.val) % 3) ((3 - y.val) % 3) = Nat.beq y.val x.val := by decide +kernel
theorem mir_nei : ∀ j i : Fin 3, Nat.beq (2 - i.val) ((3 - j.val) % 3) = Nat.beq j.val (pl i.val 1) ∧ Nat.beq ((3 - j.val) % 3) (pl (2 - i.val) 1) = Nat.beq i.val j.val := by decide +kernel
theorem wt3_rev (x y z : Int) : wt3 x y z = wt3 z y x := by unfold wt3; omega

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} (h : Close L a b D sb sa)
include h
theorem mir_LB (v w : Fin n) : LB (mir D) (fun v => 6 - sb v) v w = LB D sb w v := bool_congr ((LB_iff _ _).trans ((mir_lb h v w).trans (LB_iff _ _).symm))
theorem mir_LA (s t : Fin m) : LA (mir D) (fun s => 6 - sa s) s t = LA D sa t s := bool_congr ((LA_iff _ _).trans ((mir_la h s t).trans (LA_iff _ _).symm))
theorem mir_IV (v : Fin n) (s : Fin m) : IV (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) v s = IV D sb sa v s := bool_congr ((IV_iff _ _).trans ((mir_inv h v s).trans (IV_iff _ _).symm))
theorem mir_lf_b (v : Fin n) : lf (LB (mir D) fun v => 6 - sb v) v = rg (LB D sb) v := su_congr fun w => congrArg bi (mir_LB h w v)
theorem mir_rg_b (v : Fin n) : rg (LB (mir D) fun v => 6 - sb v) v = lf (LB D sb) v := su_congr fun w => congrArg bi (mir_LB h v w)
theorem mir_lf_a (s : Fin m) : lf (LA (mir D) fun s => 6 - sa s) s = rg (LA D sa) s := su_congr fun w => congrArg bi (mir_LA h w s)
theorem mir_rg_a (s : Fin m) : rg (LA (mir D) fun s => 6 - sa s) s = lf (LA D sa) s := su_congr fun w => congrArg bi (mir_LA h s w)

theorem mir_b (v : Fin n) :
    rho (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (mir D) (fun v => 6 - sb v) fun s => 6 - sa s) v = lam (gb sb) (ga sa) (off D sb sa) v ∧
    rho' (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (mir D) (fun v => 6 - sb v) fun s => 6 - sa s) v = lam' (gb sb) (ga sa) (off D sb sa) v ∧
    xr (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (mir D) (fun v => 6 - sb v) fun s => 6 - sa s) v = xl (gb sb) (ga sa) (off D sb sa) v ∧
    lam (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (mir D) (fun v => 6 - sb v) fun s => 6 - sa s) v = rho (gb sb) (ga sa) (off D sb sa) v ∧
    lam' (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (mir D) (fun v => 6 - sb v) fun s => 6 - sa s) v = rho' (gb sb) (ga sa) (off D sb sa) v ∧
    xl (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (mir D) (fun v => 6 - sb v) fun s => 6 - sa s) v = xr (gb sb) (ga sa) (off D sb sa) v := by
  have k := fun s : Fin m => mir_kinds ⟨gb sb v, gb_lt sb v⟩ ⟨ga sa s, h.ga_lt s⟩ ⟨off D sb sa v s, off_lt D sb sa v s⟩
  refine ⟨su_congr fun s => congrArg bi ?_, su_congr fun s => congrArg bi ?_, su_congr fun s => congrArg bi ?_, su_congr fun s => congrArg bi ?_, su_congr fun s => congrArg bi ?_, su_congr fun s => congrArg bi ?_⟩ <;>
    rw [mir_gb h, mir_ga h, mir_off h]
  · exact (k s).1
  · exact (k s).2.1
  · exact (k s).2.2.1
  · exact (k s).2.2.2.2.1
  · exact (k s).2.2.2.1
  · exact (k s).2.2.2.2.2.1
theorem mir_a (t : Fin m) :
    sig (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (mir D) (fun v => 6 - sb v) fun s => 6 - sa s) t = mu (gb sb) (ga sa) (off D sb sa) t ∧
    sig' (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (mir D) (fun v => 6 - sb v) fun s => 6 - sa s) t = mu' (gb sb) (ga sa) (off D sb sa) t ∧
    yl (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (mir D) (fun v => 6 - sb v) fun s => 6 - sa s) t = yr (gb sb) (ga sa) (off D sb sa) t ∧
    mu (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (mir D) (fun v => 6 - sb v) fun s => 6 - sa s) t = sig (gb sb) (ga sa) (off D sb sa) t ∧
    mu' (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (mir D) (fun v => 6 - sb v) fun s => 6 - sa s) t = sig' (gb sb) (ga sa) (off D sb sa) t ∧
    yr (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (mir D) (fun v => 6 - sb v) fun s => 6 - sa s) t = yl (gb sb) (ga sa) (off D sb sa) t := by
  have k := fun v : Fin n => mir_kinds_a ⟨gb sb v, gb_lt sb v⟩ ⟨ga sa t, h.ga_lt t⟩ ⟨off D sb sa v t, off_lt D sb sa v t⟩
  refine ⟨su_congr fun s => congrArg bi ?_, su_congr fun s => congrArg bi ?_, su_congr fun s => congrArg bi ?_, su_congr fun s => congrArg bi ?_, su_congr fun s => congrArg bi ?_, su_congr fun s => congrArg bi ?_⟩ <;>
    rw [mir_gb h, mir_ga h, mir_off h]
  · exact (k s).2.1
  · exact (k s).1
  · exact (k s).2.2.1
  · exact (k s).2.2.2.1
  · exact (k s).2.2.2.2.1
  · exact (k s).2.2.2.2.2
theorem mir_OL (q : Fin n) (p : Fin m) : OL (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (mir D) (fun v => 6 - sb v) fun s => 6 - sa s) q p = OR (gb sb) (ga sa) (off D sb sa) q p := by
  unfold OL OR
  rw [mir_gb h, mir_ga h, mir_off h]
  exact (mir_kinds ⟨gb sb q, gb_lt sb q⟩ ⟨ga sa p, h.ga_lt p⟩ ⟨off D sb sa q p, off_lt D sb sa q p⟩).2.2.2.2.2.2.2
theorem mir_OR (q : Fin n) (p : Fin m) : OR (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (mir D) (fun v => 6 - sb v) fun s => 6 - sa s) q p = OL (gb sb) (ga sa) (off D sb sa) q p := by
  unfold OL OR
  rw [mir_gb h, mir_ga h, mir_off h]
  exact (mir_kinds ⟨gb sb q, gb_lt sb q⟩ ⟨ga sa p, h.ga_lt p⟩ ⟨off D sb sa q p, off_lt D sb sa q p⟩).2.2.2.2.2.2.1
theorem mir_dev_b' {j : Nat} (hj : j < 3) : dev (gb fun v => 6 - sb v) b j = dev (gb sb) b ((3 - j) % 3) := by unfold dev; rw [mir_gsb h hj]
theorem mir_dev_a' {i : Nat} (hi : i < 3) : dev (ga fun s => 6 - sa s) a i = dev (ga sa) a (2 - i) := by unfold dev; rw [mir_gsa h hi]

theorem mir_XB {v w : Fin n} (r : LB D sb w v = true) : XB (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) a v w = XB D sb sa a w v := by
  have g := (ord_b (D := D) h.rb).grp w v r
  have hj := gb_lt sb w
  rw [h.mir.XB_eq ((mir_LB h v w).trans r), h.XB_eq r, (mir_b h v).1, (mir_b h v).2.1, (mir_b h w).2.2.2.1, (mir_b h w).2.2.2.2.1, mir_gb h v, ← g,
    mir_dev_a' h (Nat.mod_lt _ (by decide)), mir_dev_a' h (pl_lt _ _), mir_dev_a' h (pl_lt _ _)]
  have e : 2 - (3 - gb sb w) % 3 = pl (gb sb w) 2 ∧ 2 - pl ((3 - gb sb w) % 3) 1 = pl (gb sb w) 1 ∧ 2 - pl ((3 - gb sb w) % 3) 2 = gb sb w := by
    generalize gb sb w = j at hj
    revert j; decide
  rw [e.1, e.2.1, e.2.2, wt3_rev]
  congr 1 <;> omega
theorem mir_XA {s t : Fin m} (r : LA D sa t s = true) : XA (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) b s t = XA D sb sa b t s := by
  have g := (ord_a (D := D) h.ra).grp t s r
  have hj := h.ga_lt t
  rw [h.mir.XA_eq ((mir_LA h s t).trans r), h.XA_eq r, (mir_a h t).1, (mir_a h t).2.1, (mir_a h s).2.2.2.1, (mir_a h s).2.2.2.2.1, mir_ga h s, ← g,
    mir_dev_b' h (by omega), mir_dev_b' h (pl_lt _ _), mir_dev_b' h (pl_lt _ _)]
  have e : (3 - (2 - ga sa t)) % 3 = pl (ga sa t) 1 ∧ (3 - pl (2 - ga sa t) 1) % 3 = ga sa t ∧ (3 - pl (2 - ga sa t) 2) % 3 = pl (ga sa t) 2 := by
    generalize ga sa t = j at hj
    revert j; decide
  rw [e.1, e.2.1, e.2.2]
  unfold wt3
  grind
theorem mir_EL (q : Fin n) (p : Fin m) : EL (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) q p = ER D sb sa q p := by
  have hj := gb_lt sb q
  have hi := h.ga_lt p
  have s1 : (su fun w => bi (LB (mir D) (fun v => 6 - sb v) q w) * lam (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (mir D) (fun v => 6 - sb v) fun s => 6 - sa s) w) =
      su fun w => bi (LB D sb w q) * rho (gb sb) (ga sa) (off D sb sa) w := su_congr fun w => by rw [mir_LB h, (mir_b h w).2.2.2.1]
  have s2 : (su fun t => bi (LA (mir D) (fun s => 6 - sa s) p t) * sig (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (mir D) (fun v => 6 - sb v) fun s => 6 - sa s) t) =
      su fun t => bi (LA D sa t p) * mu (gb sb) (ga sa) (off D sb sa) t := su_congr fun t => by rw [mir_LA h, (mir_a h t).1]
  have s3 : (su fun w => bi (LB (mir D) (fun v => 6 - sb v) w q) * xr (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (mir D) (fun v => 6 - sb v) fun s => 6 - sa s) w) =
      su fun w => bi (LB D sb q w) * xl (gb sb) (ga sa) (off D sb sa) w := su_congr fun w => by rw [mir_LB h, (mir_b h w).2.2.1]
  have s4 : (su fun t => bi (LA (mir D) (fun s => 6 - sa s) t p) * yr (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (mir D) (fun v => 6 - sb v) fun s => 6 - sa s) t) =
      su fun t => bi (LA D sa p t) * yl (gb sb) (ga sa) (off D sb sa) t := su_congr fun t => by rw [mir_LA h, (mir_a h t).2.2.2.2.2]
  have e : (3 - pl ((3 - gb sb q) % 3) 1) % 3 = pl (gb sb q) 2 ∧ 2 - pl ((3 - gb sb q) % 3) 2 = gb sb q ∧ 2 - (3 - gb sb q) % 3 = pl (gb sb q) 2 := by
    generalize gb sb q = j at hj
    revert j; decide
  have e' : (3 - pl (2 - ga sa p) 1) % 3 = ga sa p := by
    generalize ga sa p = i at hi
    revert i; decide
  unfold EL ER HL HR
  rw [s1, s2, s3, s4, mir_lf_b h, mir_rg_b h, mir_lf_a h, mir_rg_a h, mir_gb h, mir_ga h, mir_gsb h (pl_lt _ _), mir_gsa h (pl_lt _ _), mir_gsa h (Nat.mod_lt _ (by decide)), mir_gsb h (pl_lt _ _), e.1, e.2.1, e.2.2, e']
theorem mir_side (O O' : Fin n → Fin m → Bool) (hO : ∀ q p, O' q p = O q p) : side (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) O' = side D sb sa O := by
  have e : ∀ v, eb O' v = eb O v := fun v => su_congr fun p => congrArg bi (hO v p)
  unfold side
  rw [su_comm fun v w => bi (LB D sb v w) * (rho' (gb sb) (ga sa) (off D sb sa) v * eb O w + eb O v * lam' (gb sb) (ga sa) (off D sb sa) w)]
  refine su_congr fun v => su_congr fun w => ?_
  rw [mir_LB h, (mir_b h v).2.1, (mir_b h w).2.2.2.2.1, e, e]
  grind
theorem mir_gL : gL (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) = gR D sb sa := by
  unfold gL gR
  rw [mir_side h _ _ (mir_OL h)]
  refine congrArg (· + _) (su_congr fun q => su_congr fun p => ?_)
  rw [mir_OL h, mir_EL h]
theorem mir_SXB {j : Nat} (hj : j < 3) : SXB (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) a j = SXB D sb sa a ((3 - j) % 3) := by
  unfold SXB
  rw [su_comm fun v w => bi (LB D sb v w) * (bi (Nat.beq (gb sb v) ((3 - j) % 3)) * XB D sb sa a v w)]
  refine su_congr fun v => su_congr fun w => ?_
  rw [mir_LB h]
  refine bi_mul_congr fun r => ?_
  rw [mir_XB h r, mir_gb h, (ord_b (D := D) h.rb).grp w v r]
  refine congrArg (· * _) (congrArg bi (bool_congr ?_))
  have := gb_lt sb v
  rw [beq_iff, beq_iff]; omega
theorem mir_SXA {i : Nat} (hi : i < 3) : SXA (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) b i = SXA D sb sa b (2 - i) := by
  unfold SXA
  rw [su_comm fun v w => bi (LA D sa v w) * (bi (Nat.beq (ga sa v) (2 - i)) * XA D sb sa b v w)]
  refine su_congr fun v => su_congr fun w => ?_
  rw [mir_LA h]
  refine bi_mul_congr fun r => ?_
  rw [mir_XA h r, mir_ga h, (ord_a (D := D) h.ra).grp w v r]
  refine congrArg (· * _) (congrArg bi (bool_congr ?_))
  have := h.ga_lt v
  rw [beq_iff, beq_iff]; omega
theorem mir_SR (v w : Fin n) (s t : Fin m) : SR (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) v w s t = SL D sb sa w v t s := by
  unfold SR SL
  cases r : LB D sb w v
  · rw [nR_b ((mir_LB h v w).trans r), nL_b rfl]
  · have g := (ord_b (D := D) h.rb).grp w v r
    unfold nR nL nov
    rw [mir_LB h, mir_LA h, r, mir_gb h, mir_ga h, mir_ga h, mir_off h, mir_off h, mir_off h, ← g, mir_slk ⟨off D sb sa v t, off_lt D sb sa v t⟩ ⟨off D sb sa v s, off_lt D sb sa v s⟩ ⟨off D sb sa w t, off_lt D sb sa w t⟩,
      (mir_nei ⟨gb sb w, gb_lt sb w⟩ ⟨ga sa s, h.ga_lt s⟩).1, (mir_nei ⟨gb sb w, gb_lt sb w⟩ ⟨ga sa t, h.ga_lt t⟩).1, mir_IV h, mir_IV h, mir_IV h, mir_IV h]
    dsimp only
    cases Nat.beq (gb sb w) (pl (ga sa s) 1) <;> cases Nat.beq (gb sb w) (pl (ga sa t) 1) <;> cases IV D sb sa v s <;> cases IV D sb sa v t <;> cases IV D sb sa w s <;> cases IV D sb sa w t <;> rfl
theorem mir_SL (v w : Fin n) (s t : Fin m) : SL (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) v w s t = SR D sb sa w v t s := by
  unfold SR SL
  cases r : LB D sb w v
  · rw [nL_b ((mir_LB h v w).trans r), nR_b rfl]
  · have g := (ord_b (D := D) h.rb).grp w v r
    unfold nR nL nov
    rw [mir_LB h, mir_LA h, r, mir_gb h, mir_ga h, mir_ga h, mir_off h, mir_off h, mir_off h, ← g, mir_slk ⟨off D sb sa w s, off_lt D sb sa w s⟩ ⟨off D sb sa v s, off_lt D sb sa v s⟩ ⟨off D sb sa w t, off_lt D sb sa w t⟩,
      (mir_nei ⟨gb sb w, gb_lt sb w⟩ ⟨ga sa s, h.ga_lt s⟩).2, (mir_nei ⟨gb sb w, gb_lt sb w⟩ ⟨ga sa t, h.ga_lt t⟩).2, mir_IV h, mir_IV h, mir_IV h, mir_IV h]
    dsimp only
    cases Nat.beq (ga sa s) (gb sb w) <;> cases Nat.beq (ga sa t) (gb sb w) <;> cases IV D sb sa v s <;> cases IV D sb sa v t <;> cases IV D sb sa w s <;> cases IV D sb sa w t <;> rfl
theorem mir_SR2 (v w : Fin n) (s t : Fin m) : SR2 (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) v w s t = SL2 D sb sa w v t s := by
  unfold SR2 SL2
  rw [mir_SR h, mir_off h, mir_off h]
  exact congrArg (_ && ·) (mir_same ⟨off D sb sa v s, off_lt D sb sa v s⟩ ⟨off D sb sa w t, off_lt D sb sa w t⟩)
theorem mir_SL2 (v w : Fin n) (s t : Fin m) : SL2 (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) v w s t = SR2 D sb sa w v t s := by
  unfold SR2 SL2
  rw [mir_SL h, mir_off h, mir_off h]
  exact congrArg (_ && ·) (mir_same ⟨off D sb sa v s, off_lt D sb sa v s⟩ ⟨off D sb sa w t, off_lt D sb sa w t⟩)
theorem mir_SQR {j : Nat} (hj : j < 3) : SQR (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) j = SQL D sb sa (2 - j) := by
  unfold SQR SQL
  rw [← q4_b, ← q4_a]
  refine su_congr fun v => su_congr fun w => su_congr fun s => su_congr fun t => ?_
  dsimp only
  rw [mir_SR h, mir_SR2 h]
  cases r : SL D sb sa v w s t
  · have r2 : SL2 D sb sa v w s t = false := by unfold SL2; rw [r]; rfl
    rw [r2]; simp only [bi_false (p := false) rfl, Int.add_zero, Int.mul_zero]
  · refine congrArg (· * _) (congrArg bi (bool_congr ?_))
    have r' : LB D sb v w = true ∧ gb sb v = pl (ga sa s) 1 := by
      unfold SL nL at r
      simp only [Bool.and_eq_true, beq_iff] at r
      exact ⟨r.2.2.1.1, r.1.1⟩
    have g := (ord_b (D := D) h.rb).grp v w r'.1
    have e : pl (ga sa s) 1 = (ga sa s + 1) % 3 := rfl
    have := h.ga_lt s
    rw [beq_iff, beq_iff, mir_gb h]; omega
theorem mir_SQL {i : Nat} (hi : i < 3) : SQL (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) i = SQR D sb sa (2 - i) := by
  unfold SQR SQL
  rw [← q4_b, ← q4_a]
  refine su_congr fun v => su_congr fun w => su_congr fun s => su_congr fun t => ?_
  dsimp only
  rw [mir_SL h, mir_SL2 h]
  cases r : SR D sb sa v w s t
  · have r2 : SR2 D sb sa v w s t = false := by unfold SR2; rw [r]; rfl
    rw [r2]; simp only [bi_false (p := false) rfl, Int.add_zero, Int.mul_zero]
  · refine congrArg (· * _) (congrArg bi (bool_congr ?_))
    have r' : ga sa t = gb sb v := by
      unfold SR nR at r
      simp only [Bool.and_eq_true, beq_iff] at r
      exact r.1.2
    have := h.ga_lt t
    rw [beq_iff, beq_iff, mir_ga h]; omega
theorem mir_surplus : surplus (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) a b = surplus D sb sa a b := by
  rw [h.mir.surplus_eq, h.surplus_eq, mir_SXB h (j := 0) (by decide), mir_SXB h (j := 1) (by decide), mir_SXB h (j := 2) (by decide),
    mir_SXA h (i := 0) (by decide), mir_SXA h (i := 1) (by decide), mir_SXA h (i := 2) (by decide), mir_SQR h (j := 0) (by decide), mir_SQR h (j := 1) (by decide), mir_SQR h (j := 2) (by decide),
    mir_SQL h (i := 0) (by decide), mir_SQL h (i := 1) (by decide), mir_SQL h (i := 2) (by decide)]
  show SXB D sb sa a 0 + SXB D sb sa a 2 + SXB D sb sa a 1 + (SXA D sb sa b 2 + SXA D sb sa b 1 + SXA D sb sa b 0) + 4 * (SQL D sb sa 2 + SQL D sb sa 1 + SQL D sb sa 0 + (SQR D sb sa 2 + SQR D sb sa 1 + SQR D sb sa 0)) = _
  omega
end
end BookCrossing.Stable
