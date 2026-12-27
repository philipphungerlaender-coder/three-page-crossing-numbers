import BookCrossing.Wide.Star
/-!
# Typical vertices of `B_{c+2}`

A vertex of `B_{c+2}` is typical (`typ`) if all its edges to the neighbouring groups are normal, except perhaps those to `p` and `s`. At least `0.97 b` vertices are typical (`Cor.typ_many`).
A cell is an edge with `f = 2` between a vertex `y` of `B_{c+2}` and a vertex of `A_{c+2}` different from `p`. If `y` has a cell, then every pair of `y` and a typical vertex costs something,
unless `y` has exactly one wrong edge to the left neighbour, with `f = 2` (`Cor.pay`). Vertices in pairs in the wrong order are left out.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- `10 ^ 24` -/
local notation "𝓔" => (1000000000000000000000000 : Int)

/-- the second vertex of a group -/
theorem Ord.second {n : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool} (h : Ord J R) {p : Fin n} (hp : 1 ≤ rg R p) : ∃ u, R p u = true ∧ ∀ t, R p t = true → t = u ∨ R u t = true := by
  have key : ∀ (k : Nat) (w : Fin n), lf R w ≤ k → R p w = true → ∃ u, R p u = true ∧ ∀ t, R p t = true → t = u ∨ R u t = true := by
    intro k
    induction k with
    | zero => exact fun w hw r => absurd (h.lf_lt r) (by have := lf_nonneg (R := R) p; omega)
    | succ k ih =>
      intro w hw r
      by_cases g : ∃ x, R p x = true ∧ R x w = true
      · obtain ⟨x, h1, h2⟩ := g
        exact ih x (by have := h.lf_lt h2; omega) h1
      · refine ⟨w, r, fun t ht => ?_⟩
        rcases h.tot t w ((h.grp p t ht).symm.trans (h.grp p w r)) with e | e | e
        · exact Or.inl e
        · exact absurd ⟨t, ht, e⟩ g
        · exact Or.inr e
  obtain ⟨w, hw⟩ := su_exists hp
  exact key (lf R w).toNat w (by have := lf_nonneg (R := R) w; omega) hw

section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int} {p s : Fin m}
/-- the number of wrong edges from `v` to the right neighbour, except those to `p` -/
def wrR (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (p : Fin m) (v : Fin n) : Int := su fun t => bi (LA D sa p t) * bi (Nat.beq (ga sa t) (gb sb v) && !Nat.beq (off D sb sa v t) 0)
/-- the number of wrong edges from `v` to the left neighbour, except those to `s` -/
def wrL (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (s : Fin m) (v : Fin n) : Int := su fun t => bi (LA D sa t s) * bi (Nat.beq (ga sa t) (pl (gb sb v) 2) && !Nat.beq (off D sb sa v t) 0)
theorem wrR_nonneg (v : Fin n) : 0 ≤ wrR D sb sa p v := su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (bi_nonneg _)
theorem mir_wrR (h : Close L a b D sb sa) (v : Fin n) : wrR (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s v = wrL D sb sa s v := su_congr fun t => by
  rw [mir_LA h, mir_ga h, mir_gb h, mir_off h]
  exact congrArg (_ * ·) (congrArg bi (mir_kinds ⟨gb sb v, gb_lt sb v⟩ ⟨ga sa t, h.ga_lt t⟩ ⟨off D sb sa v t, off_lt D sb sa v t⟩).2.2.1)
/-- the typical vertices of `B_{c+2}` -/
def typ (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (c : Nat) (p s : Fin m) (v : Fin n) : Bool := Nat.beq (gb sb v) (pl c 2) && (decide (wrR D sb sa p v = 0) && decide (wrL D sb sa s v = 0))

theorem wrR_zero {v : Fin n} (e : wrR D sb sa p v = 0) {t : Fin m} (r : LA D sa p t = true) (g : ga sa t = gb sb v) : off D sb sa v t = 0 := by
  by_cases f : off D sb sa v t = 0
  · exact f
  · exfalso
    have k := su_ge (F := fun t => bi (LA D sa p t) * bi (Nat.beq (ga sa t) (gb sb v) && !Nat.beq (off D sb sa v t) 0)) (fun _ => Int.mul_nonneg (bi_nonneg _) (bi_nonneg _)) t
    have k : _ ≤ wrR D sb sa p v := k
    rw [r, g, Nat.beq_refl, beq_ne f, e] at k
    exact absurd k (by decide)
/-- a vertex with one more wrong edge -/
theorem wrR_exists {v : Fin n} (e : wrR D sb sa p v ≠ 0) : ∃ t, LA D sa p t = true ∧ ga sa t = gb sb v ∧ off D sb sa v t ≠ 0 := by
  have k : 1 ≤ su fun t => bi (LA D sa p t && (Nat.beq (ga sa t) (gb sb v) && !Nat.beq (off D sb sa v t) 0)) := by
    have e1 : (su fun t => bi (LA D sa p t && (Nat.beq (ga sa t) (gb sb v) && !Nat.beq (off D sb sa v t) 0))) = wrR D sb sa p v := su_congr fun t => bi_and _ _
    have := wrR_nonneg (D := D) (sb := sb) (sa := sa) (p := p) v
    omega
  obtain ⟨t, ht⟩ := su_exists k
  have h1 := Bool.and_eq_true_iff.1 ht
  have h2 := Bool.and_eq_true_iff.1 h1.2
  exact ⟨t, h1.1, beq_iff.1 h2.1, not_beq_iff.1 h2.2⟩

/-- the numbers for `Cor.few_left` -/
theorem few_num {b R z : Int} (hb : 𝓔 ≤ b) (hR : 𝓔 * R ≤ b) (k : 2 * (-z * (-z + 1)) ≤ 9 * (b * R)) : 10000 * z ≤ b := by
  rcases (by omega : 10000 * z ≤ b ∨ b + 1 ≤ 10000 * z) with g | g
  · exact g
  · exfalso
    have p := Int.mul_le_mul g (by omega : b ≤ 10000 * (2 * (z - 1))) (by omega) (by omega)
    have q := Int.mul_le_mul_of_nonneg_left hR (by omega : 0 ≤ b)
    have e1 : 10000 * z * (10000 * (2 * (z - 1))) = 100000000 * (2 * (-z * (-z + 1))) := by grind
    have e2 : (b + 1) * b = b * b + b := by grind
    have e3 : b * (𝓔 * R) = 𝓔 * (b * R) := Int.mul_left_comm _ _ _
    have e4 : 0 ≤ b * b := Int.mul_nonneg (by omega) (by omega)
    omega
/-- **The vertices of `A_{c+2}` after `p` have few wrong edges to the left neighbour.** -/
theorem Cor.few_left (h : Cor R L a b D sb sa c μ τ β p s) {t : Fin m} (r : LA D sa p t = true) : 1000 * yl (gb sb) (ga sa) (off D sb sa) t ≤ b := by
  have z := h.drw.reg.sizes
  have r2 := h.drw.reg.few
  have r4 := h.drw.reg.r4
  obtain ⟨H, H0, H1, _, _, H2⟩ := h.drw.dev_b
  have u := (H2 _ (pl_lt c 2)).2
  have u' := (H2 _ (pl_lt c 2)).1
  -- the word of `p` and `t`
  have k1 : XA D sb sa b p t ≤ 9 * (b * R) := by
    refine Int.le_trans ?_ h.drw.surplus_le
    refine Int.le_trans ?_ (T_le (D := D) (sb := sb) (sa := sa) (a := a) (b := b))
    have k := su_ge2 (F := fun s t => bi (LA D sa s t) * XA D sb sa b s t) (fun _ _ => Int.mul_nonneg (bi_nonneg _) (W3_nonneg _ _)) p t
    have k : bi (LA D sa p t) * XA D sb sa b p t ≤ TA b D sb sa := k
    rw [r, bi_true (p := true) rfl, Int.one_mul] at k
    have := TB_nonneg (D := D) (sb := sb) (sa := sa) (a := a)
    omega
  rw [h.near.XA_eq r, h.hp] at k1
  have ye := yl_eq (off_lt D sb sa) (J := gb sb) (I := ga sa) t
  have ze := yr_eq (off_lt D sb sa) (J := gb sb) (I := ga sa) p
  have ep := edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) p
  have k2 := small_1000 (by omega : 1000 ≤ (L : Int)) (by omega : 0 ≤ yr (gb sb) (ga sa) (off D sb sa) p) (h.near.right_a p (by rw [h.rest]; omega))
  have k3 := few_num (b := b) (R := R) (z := yl (gb sb) (ga sa) (off D sb sa) t - dev (gb sb) b (pl c 2) - mu' (gb sb) (ga sa) (off D sb sa) p) (by omega) (by omega) (by
    refine Int.le_trans ?_ k1
    have h1 := mul_succ_nonneg (dev (gb sb) b (pl (pl c 2) 1) - (mu (gb sb) (ga sa) (off D sb sa) p + mu' (gb sb) (ga sa) (off D sb sa) p) + sig' (gb sb) (ga sa) (off D sb sa) t)
    have h2 := mul_succ_nonneg (dev (gb sb) b (pl (pl c 2) 2) + mu (gb sb) (ga sa) (off D sb sa) p + sig (gb sb) (ga sa) (off D sb sa) t)
    have e : -(yl (gb sb) (ga sa) (off D sb sa) t - dev (gb sb) b (pl c 2) - mu' (gb sb) (ga sa) (off D sb sa) p) =
        dev (gb sb) b (pl c 2) - (sig' (gb sb) (ga sa) (off D sb sa) t + sig (gb sb) (ga sa) (off D sb sa) t) + mu' (gb sb) (ga sa) (off D sb sa) p := by omega
    rw [e]
    unfold wt3; omega)
  -- the wrong edges of `p`
  have k4 : (𝓔) * yr (gb sb) (ga sa) (off D sb sa) p ≤ b :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right r4 (by omega)) (h.near.right_a p (by rw [h.rest]; omega))
  omega

/-- no pair in the wrong order contains the vertex `v` of the second part -/
def niv (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (v : Fin n) : Bool := decide ((su fun t => bi (IV D sb sa v t)) = 0)
theorem niv_iff {v : Fin n} : niv D sb sa v = true ↔ ∀ t, IV D sb sa v t = false := by
  unfold niv
  rw [decide_eq_true_eq]
  exact ⟨fun e t => Bool.eq_false_iff.2 fun r => by have := ex_su (P := fun t => IV D sb sa v t) r; omega, fun e => su_zero fun t => bi_false (e t)⟩
theorem niv_not {v : Fin n} (h : niv D sb sa v = false) : 1 ≤ su fun t => bi (IV D sb sa v t) := by
  have k := of_decide_eq_false h
  have : 0 ≤ su fun t => bi (IV D sb sa v t) := su_nonneg fun _ => bi_nonneg _
  omega
/-- there are only few pairs in the wrong order -/
theorem Drw.inv_few (h : Drw R L a b D sb sa) : 𝓔 * (su fun q => su fun t => bi (IV D sb sa q t)) ≤ b := by
  have z := h.reg.sizes
  have r2 := h.reg.few
  have hR := h.reg.hR
  have k1 := h.surplus_swaps
  have k2 := h.swaps
  have k3 := surplus_nonneg (D := D) (sb := sb) (sa := sa) (a := a) (b := b)
  have n0 : 0 ≤ su fun q => su fun t => bi (IV D sb sa q t) := su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
  generalize (su fun q => su fun t => bi (IV D sb sa q t)) = I at *
  have k4 : (4 : Int) * (a * I) ≤ 9 * R := by
    refine Int.le_of_mul_le_mul_left (a := (b : Int)) ?_ (by omega)
    have e1 : (b : Int) * (4 * (a * I)) = 4 * (a * b * I) := by grind
    have e2 : (b : Int) * (9 * R) = 9 * (b * R) := Int.mul_left_comm _ _ _
    rw [e1, e2]; omega
  have k5 := Int.mul_le_mul_of_nonneg_right z.1 n0
  omega

/-- the additional crossings of a pair of vertices -/
def SV (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (v w : Fin n) : Int := su fun s => su fun t => bi (SR D sb sa v w s t)
theorem SV_nonneg (v w : Fin n) : 0 ≤ SV D sb sa v w := su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
theorem SV_sum : 4 * (su fun v => su fun w => SV D sb sa v w) ≤ surplus D sb sa a b := sqr_le
theorem SV_ge {v w : Fin n} {s t : Fin m} (r : SR D sb sa v w s t = true) : 1 ≤ SV D sb sa v w := by
  have k := su_ge2 (F := fun s t => bi (SR D sb sa v w s t)) (fun _ _ => bi_nonneg _) s t
  rw [r] at k; exact k
/-- **Few vertices that are not near the end have a wrong edge to the right neighbour**, except those to `p`. -/
theorem Cor.bad_right (h : Cor R L a b D sb sa c μ τ β p s) : 900 * (su fun v => bi (Nat.beq (gb sb v) (pl c 2) && (decide ((b : Int) ≤ 400 * rg (LB D sb) v) && !decide (wrR D sb sa p v = 0)))) ≤ b := by
  have ob := ord_b (D := D) h.near.rb
  have oa := ord_a (D := D) h.near.ra
  have z := h.drw.reg.sizes
  have r2 := h.drw.reg.few
  have hR := h.drw.reg.hR
  have few := h.drw.inv_few
  obtain ⟨u, u1, u2⟩ := oa.second (p := p) (by rw [h.rest]; omega)
  have ju : ga sa u = pl c 2 := (oa.grp p u u1).symm.trans h.hp
  have key : ∀ v, b * bi (Nat.beq (gb sb v) (pl c 2) && (decide ((b : Int) ≤ 400 * rg (LB D sb) v) && !decide (wrR D sb sa p v = 0))) ≤
      b * bi (Nat.beq (gb sb v) (ga sa u) && !Nat.beq (off D sb sa v u) 0) + 1000 * (su fun w => SV D sb sa v w) + b * su fun t => bi (IV D sb sa v t) := fun v => by
    have n1 := Int.mul_nonneg (by omega : 0 ≤ (b : Int)) (bi_nonneg (Nat.beq (gb sb v) (ga sa u) && !Nat.beq (off D sb sa v u) 0))
    have n2 : 0 ≤ su fun w => SV D sb sa v w := su_nonneg fun w => SV_nonneg v w
    have n3 : 0 ≤ (b : Int) * su fun t => bi (IV D sb sa v t) := Int.mul_nonneg (by omega) (su_nonneg fun _ => bi_nonneg _)
    cases e : (Nat.beq (gb sb v) (pl c 2) && (decide ((b : Int) ≤ 400 * rg (LB D sb) v) && !decide (wrR D sb sa p v = 0)))
    · rw [bi_false (p := false) rfl, Int.mul_zero]; omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff] at e
      obtain ⟨e1, e2, e3⟩ := e
      rw [bi_true (p := true) rfl, Int.mul_one]
      cases iv : niv D sb sa v
      · have := Int.mul_le_mul_of_nonneg_left (niv_not iv) (by omega : 0 ≤ (b : Int)); omega
      by_cases f : off D sb sa v u = 0
      · obtain ⟨t, t1, t2, t3⟩ := wrR_exists e3
        have ut : LA D sa u t = true := (u2 t t1).resolve_left fun g => t3 (by rw [g]; exact f)
        have k1 : rg (LB D sb) v ≤ (su fun w => SV D sb sa v w) + yl (gb sb) (ga sa) (off D sb sa) t + su fun w => su fun t => bi (IV D sb sa w t) := by
          unfold rg yl
          rw [← su_add, ← su_add]
          refine su_le fun w => ?_
          have n3 := SV_nonneg (D := D) (sb := sb) (sa := sa) v w
          have n4 := bi_nonneg (Nat.beq (gb sb w) (ga sa t) && !Nat.beq (off D sb sa w t) 0)
          have n5 : 0 ≤ su fun t => bi (IV D sb sa w t) := su_nonneg fun _ => bi_nonneg _
          cases r : LB D sb v w
          · rw [bi_false (p := false) rfl]; omega
          · rw [bi_true (p := true) rfl]
            by_cases g : off D sb sa w t = 0
            · cases iw : niv D sb sa w
              · have := niv_not iw; omega
              · have := SV_ge (sr_two (niv_iff.1 iv) (niv_iff.1 iw) r ut (ju.trans e1.symm) t2 (by rw [f]; exact t3) (by rw [g]; exact t3))
                omega
            · rw [t2, ob.grp v w r, Nat.beq_refl, beq_ne g, show bi (true && !false) = 1 from rfl]; omega
        have k2 := h.few_left t1
        omega
      · rw [e1, ju, Nat.beq_refl, beq_ne f, show bi (true && !false) = 1 from rfl]; omega
  have k := su_le key
  rw [su_smul, su_add, su_add, su_smul, su_smul, su_smul] at k
  have k : b * _ ≤ b * yl (gb sb) (ga sa) (off D sb sa) u + _ + _ := k
  have k1 := h.few_left u1
  have k2 := SV_sum (D := D) (sb := sb) (sa := sa) (a := a) (b := b)
  have k3 := h.drw.surplus_le
  refine Int.le_of_mul_le_mul_left (a := (b : Int)) ?_ (by omega)
  have p1 := Int.mul_le_mul_of_nonneg_left k1 (by omega : 0 ≤ (b : Int))
  have p2 := Int.mul_le_mul_of_nonneg_left (by omega : 𝓔 * R ≤ b) (by omega : 0 ≤ (b : Int))
  have p4 := Int.mul_le_mul_of_nonneg_left few (by omega : 0 ≤ (b : Int))
  have p3 : 0 ≤ (b : Int) * b := Int.mul_nonneg (by omega) (by omega)
  rw [Int.mul_left_comm] at p1 p2 p4 ⊢
  omega
/-- the same on the other side -/
theorem Cor.bad_left (h : Cor R L a b D sb sa c μ τ β p s) : 900 * (su fun v => bi (Nat.beq (gb sb v) (pl c 2) && (decide ((b : Int) ≤ 400 * lf (LB D sb) v) && !decide (wrL D sb sa s v = 0)))) ≤ b := by
  have hN := h.near
  refine Int.le_trans (Int.le_of_eq ?_) h.mir.bad_right
  refine congrArg (900 * ·) (su_congr fun v => congrArg bi ?_)
  rw [mir_wrR hN, mir_rg_b hN, mir_gb hN]
  refine congrArg (· && _) (bool_congr ?_)
  have := gb_lt sb v
  have hc := h.hc
  have e1 : pl c 2 = (c + 2) % 3 := rfl
  have e2 : pl (2 - c) 2 = (2 - c + 2) % 3 := rfl
  rw [beq_iff, beq_iff]; omega
/-- **Most vertices of `B_{c+2}` are typical.** -/
theorem Cor.typ_many (h : Cor R L a b D sb sa c μ τ β p s) : 97 * (b : Int) ≤ 100 * su fun v => bi (typ D sb sa c p s v) := by
  have ob := ord_b (D := D) h.near.rb
  have z := h.drw.reg.sizes
  obtain ⟨H, H0, H1, _, _, H2⟩ := h.drw.dev_b
  have u := (H2 _ (pl_lt c 2)).1
  have b1 := h.bad_right
  have b2 := h.bad_left
  have e1 : 200 * (su fun v => bi (Nat.beq (gb sb v) (pl c 2) && !decide ((b : Int) ≤ 400 * lf (LB D sb) v))) ≤ (b : Int) + 200 := ob.few _ (pl c 2) (fun v r => beq_iff.1 (Bool.and_eq_true_iff.1 r).1) (by decide) (by omega) fun v r => by
    have r := (Bool.and_eq_true_iff.1 r).2
    rw [Bool.not_eq_true', decide_eq_false_iff_not] at r; omega
  have e2 : 200 * (su fun v => bi (Nat.beq (gb sb v) (pl c 2) && !decide ((b : Int) ≤ 400 * rg (LB D sb) v))) ≤ (b : Int) + 200 := ob.rev.few _ (pl c 2) (fun v r => beq_iff.1 (Bool.and_eq_true_iff.1 r).1) (by decide) (by omega) fun v r => by
    have r := (Bool.and_eq_true_iff.1 r).2
    rw [Bool.not_eq_true', decide_eq_false_iff_not] at r
    show 200 * (2 * rg (LB D sb) v + 1) ≤ _
    omega
  have k : gs (gb sb) (pl c 2) ≤ (su fun v => bi (typ D sb sa c p s v)) + (su fun v => bi (Nat.beq (gb sb v) (pl c 2) && !decide ((b : Int) ≤ 400 * lf (LB D sb) v))) + (su fun v => bi (Nat.beq (gb sb v) (pl c 2) && !decide ((b : Int) ≤ 400 * rg (LB D sb) v)))
      + (su fun v => bi (Nat.beq (gb sb v) (pl c 2) && (decide ((b : Int) ≤ 400 * rg (LB D sb) v) && !decide (wrR D sb sa p v = 0)))) + su fun v => bi (Nat.beq (gb sb v) (pl c 2) && (decide ((b : Int) ≤ 400 * lf (LB D sb) v) && !decide (wrL D sb sa s v = 0))) := by
    unfold gs typ
    rw [← su_add, ← su_add, ← su_add, ← su_add]
    refine su_le fun v => ?_
    cases Nat.beq (gb sb v) (pl c 2) <;> cases decide (wrR D sb sa p v = 0) <;> cases decide (wrL D sb sa s v = 0) <;> cases decide ((b : Int) ≤ 400 * lf (LB D sb) v) <;> cases decide ((b : Int) ≤ 400 * rg (LB D sb) v) <;> decide
  unfold dev at u
  omega

/-- the words of the vertices of `B_{c+2}` -/
theorem Cor.XB2 (h : Cor R L a b D sb sa c μ τ β p s) {v w : Fin n} (r : LB D sb v w = true) (jv : gb sb v = pl c 2) : XB D sb sa a v w =
    wt3 (0 - (rho (gb sb) (ga sa) (off D sb sa) v + rho' (gb sb) (ga sa) (off D sb sa) v) + lam' (gb sb) (ga sa) (off D sb sa) w) (-2 + rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w)
      (0 - (lam' (gb sb) (ga sa) (off D sb sa) w + lam (gb sb) (ga sa) (off D sb sa) w) + rho' (gb sb) (ga sa) (off D sb sa) v) := by
  have pp := pl_12 h.hc
  rw [h.near.XB_eq r, jv, pp.2.2.1, pp.2.2.2, h.t0, h.t1, h.t2]
/-- a typical vertex has at most one wrong edge to each neighbour -/
theorem Cor.typ_xl (h : Cor R L a b D sb sa c μ τ β p s) {v : Fin n} (jv : gb sb v = pl c 2) (e : wrL D sb sa s v = 0) : xl (gb sb) (ga sa) (off D sb sa) v ≤ 1 := by
  have oa := ord_a (D := D) h.near.ra
  have pp := pl_12 h.hc
  have k : xl (gb sb) (ga sa) (off D sb sa) v ≤ (su fun x => bi (decide (s = x))) + wrL D sb sa s v := by
    unfold xl wrL
    rw [← su_add]
    refine su_le fun x => ?_
    by_cases e1 : ga sa x = pl c 1
    · rcases oa.tot x s (e1.trans h.hs.symm) with e2 | e2 | e2
      · subst e2
        have := (bi_01 (Nat.beq (ga sa x) (pl (gb sb v) 2) && !Nat.beq (off D sb sa v x) 0)).2
        have := Int.mul_nonneg (bi_nonneg (LA D sa x x)) (bi_nonneg (Nat.beq (ga sa x) (pl (gb sb v) 2) && !Nat.beq (off D sb sa v x) 0))
        rw [bi_true (decide_eq_true rfl)]; omega
      · have := bi_nonneg (decide (s = x))
        show _ ≤ _ + bi (LA D sa x s) * bi (Nat.beq (ga sa x) (pl (gb sb v) 2) && !Nat.beq (off D sb sa v x) 0)
        rw [e2, bi_true (p := true) rfl, Int.one_mul]; omega
      · have := ex_su (P := fun y => LA D sa s y) e2
        have := h.ls
        unfold rg at this; omega
    · rw [jv, pp.2.2.2, beq_ne e1, Bool.false_and, bi_false (p := false) rfl, Int.mul_zero]
      have := bi_nonneg (decide (s = x)); omega
  rw [su_eq1] at k
  omega
theorem Cor.typ_xr (h : Cor R L a b D sb sa c μ τ β p s) {v : Fin n} (jv : gb sb v = pl c 2) (e : wrR D sb sa p v = 0) (f : off D sb sa v p = 0) : xr (gb sb) (ga sa) (off D sb sa) v = 0 := su_zero fun x => bi_false (by
  have oa := ord_a (D := D) h.near.ra
  by_cases e1 : ga sa x = gb sb v
  · have g : off D sb sa v x = 0 := by
      rcases oa.tot p x (h.hp.trans (jv.symm.trans e1.symm)) with e2 | e2 | e2
      · rw [← e2]; exact f
      · exact wrR_zero e e2 e1
      · have := ex_su (P := fun y => LA D sa y p) e2
        have := h.lp
        unfold lf at this; omega
    rw [g]; exact Bool.and_false _
  · rw [beq_ne e1]; rfl)

/-- what a pair of vertices of `B_{c+2}` costs -/
def CT (a : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (y v : Fin n) : Int := bi (LB D sb y v) * (XB D sb sa a y v + 4 * SV D sb sa y v) + bi (LB D sb v y) * (XB D sb sa a v y + 4 * SV D sb sa v y)
/-- **Every vertex with a cell pays for every typical vertex**, or it has exactly one wrong edge to the left neighbour. -/
theorem Cor.pay (h : Cor R L a b D sb sa c μ τ β p s) {y : Fin n} {t : Fin m} (jy : gb sb y = pl c 2) (pt : LA D sa p t = true) (ft : off D sb sa y t = 2) {v : Fin n} (tv : typ D sb sa c p s v = true)
    (hy : ∀ t, IV D sb sa y t = false) (hv : ∀ t, IV D sb sa v t = false) :
    4 ≤ CT a D sb sa y v ∨ (xr (gb sb) (ga sa) (off D sb sa) v = 0 ∧ lam (gb sb) (ga sa) (off D sb sa) y = 1 ∧ lam' (gb sb) (ga sa) (off D sb sa) y = 0) := by
  have ob := ord_b (D := D) h.near.rb
  have oa := ord_a (D := D) h.near.ra
  have it : ga sa t = pl c 2 := (oa.grp p t pt).symm.trans h.hp
  unfold typ at tv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff] at tv
  obtain ⟨jv, v1, v2⟩ := tv
  have vt : off D sb sa v t = 0 := wrR_zero v1 pt (it.trans jv.symm)
  have xx := XB_nonneg (D := D) (sb := sb) (sa := sa) (a := a) y v
  have xx' := XB_nonneg (D := D) (sb := sb) (sa := sa) (a := a) v y
  have sv := SV_nonneg (D := D) (sb := sb) (sa := sa) y v
  have sv' := SV_nonneg (D := D) (sb := sb) (sa := sa) v y
  rcases ob.tot y v (jy.trans jv.symm) with e | e | e
  · subst e; rw [ft] at vt; exact absurd vt (by decide)
  · -- `v` comes after `y`
    left
    unfold CT
    rw [e, ob.asy y v e, bi_true (p := true) rfl, bi_false (p := false) rfl, Int.one_mul, Int.zero_mul]
    by_cases g : off D sb sa y p = 2
    · have two : 2 ≤ rho' (gb sb) (ga sa) (off D sb sa) y := by
        have k : (su fun x => bi (decide (p = x)) + bi (decide (t = x))) ≤ rho' (gb sb) (ga sa) (off D sb sa) y := su_le fun x => by
          by_cases e1 : p = x
          · subst e1
            have e2 : t ≠ p := fun e => by rw [e, oa.irr] at pt; exact Bool.noConfusion pt
            rw [decide_eq_true rfl, decide_eq_false e2, h.hp, jy, g, Nat.beq_refl]; decide
          · by_cases e2 : t = x
            · subst e2
              rw [decide_eq_false e1, decide_eq_true rfl, it, jy, ft, Nat.beq_refl]; decide
            · rw [decide_eq_false e1, decide_eq_false e2]; exact bi_nonneg _
        rw [su_add, su_eq1, su_eq1] at k
        omega
      have xe := xl_eq (off_lt D sb sa) (J := gb sb) (I := ga sa) v
      have k := h.typ_xl jv v2
      have q : 4 ≤ XB D sb sa a y v := by
        rw [h.XB2 e jy]
        refine Int.not_lt.1 fun f => ?_
        have := (wt3_zero f).2.2
        omega
      omega
    · have := SV_ge (sr_two hy hv e pt (h.hp.trans jy.symm) (it.trans jy.symm) (by rw [ft]; exact fun e => g e.symm) (by rw [ft, vt]; decide))
      omega
  · -- `v` comes before `y`
    by_cases g : off D sb sa v p = 0
    · have x0 := h.typ_xr jv v1 g
      have ev := no_edges.1 x0
      have ey := edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) y
      by_cases f : XB D sb sa a v y < 4
      · right
        rw [h.XB2 e jv, ev.1, ev.2] at f
        have := wt3_zero f
        exact ⟨x0, by omega, by omega⟩
      · left
        unfold CT
        rw [e, ob.asy v y e, bi_true (p := true) rfl, bi_false (p := false) rfl, Int.one_mul, Int.zero_mul]
        omega
    · left
      have := SV_ge (sr_two hv hy e pt (h.hp.trans jv.symm) (it.trans jv.symm) (by rw [vt]; exact fun e => g e.symm) (by rw [ft, vt]; decide))
      unfold CT
      rw [e, ob.asy v y e, bi_true (p := true) rfl, bi_false (p := false) rfl, Int.one_mul, Int.zero_mul]
      omega
end
end BookCrossing.Stable
