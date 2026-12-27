import BookCrossing.Wide.Value
/-!
# The two corners next to the smaller group of the first part

Two vertices are missing in the group `A_c`; nothing is assumed about the sizes of the groups of the second part. Let `p` be the first vertex of `A_{c+2}` and `s` the last vertex of `A_{c+1}` (`Cor`).
The edges with `f = 2` between `B_{c+1}` and `p` are the special ones on this side. `Cor.side_ge` is an exact lower bound for their contribution. The mirror image gives the other side.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- `10 ^ 24` -/
local notation "𝓔" => (1000000000000000000000000 : Int)

/-- the value of the first wrong edge at the corner -/
def V0 (a b β : Int) : Int := -b + a * (1 - β) + 2 * β - 1

section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
theorem mir_excess_a (h : Close L a b D sb sa) : excess (ga fun s => 6 - sa s) a = excess (ga sa) a := by
  unfold excess dev
  rw [mir_gsa h (by decide : 0 < 3), mir_gsa h (by decide : 1 < 3), mir_gsa h (by decide : 2 < 3)]
  show pos (gs (ga sa) 2 - a) + pos (gs (ga sa) 1 - a) + pos (gs (ga sa) 0 - a) = _
  omega
theorem mir_excess_b (h : Close L a b D sb sa) : excess (gb fun v => 6 - sb v) b = excess (gb sb) b := by
  unfold excess dev
  rw [mir_gsb h (by decide : 0 < 3), mir_gsb h (by decide : 1 < 3), mir_gsb h (by decide : 2 < 3)]
  show pos (gs (gb sb) 0 - b) + pos (gs (gb sb) 2 - b) + pos (gs (gb sb) 1 - b) = _
  omega
/-- the mirror image -/
theorem Drw.mir (h : Drw R L a b D sb sa) : Drw R L a b (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) where
  near := h.near.mir
  reg := h.reg
  hX := by rw [mir_excess_a h.near]; exact h.hX
  hY := by rw [mir_excess_b h.near]; exact h.hY
  hD := fun j hj => by rw [mir_dev_b' h.near hj]; exact h.hD _ (Nat.mod_lt _ (by decide))
  hM := by rw [mir_mm h.near]; exact h.hM
  hm := h.hm
  hn := h.hn
  hn2 := h.hn2
  hc := by rw [crossings_mir]; exact h.hc
end

/-- **Two vertices are missing in the group `A_c`.** The groups `B_c`, `B_{c+1}`, `B_{c+2}` have `b - μ`, `b - τ`, `b - β` vertices. -/
structure Cor {m n : Nat} (R : Int) (L a b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (c : Nat) (μ τ β : Int) (p s : Fin m) : Prop where
  drw : Drw R L a b D sb sa
  hc : c < 3
  t0 : dev (ga sa) a c = -2
  t1 : dev (ga sa) a (pl c 1) = 0
  t2 : dev (ga sa) a (pl c 2) = 0
  u0 : dev (gb sb) b c = -μ
  u1 : dev (gb sb) b (pl c 1) = -τ
  u2 : dev (gb sb) b (pl c 2) = -β
  hp : ga sa p = pl c 2
  lp : lf (LA D sa) p = 0
  hs : ga sa s = pl c 1
  ls : rg (LA D sa) s = 0

section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int} {p s : Fin m}
theorem Cor.near (h : Cor R L a b D sb sa c μ τ β p s) : Close L a b D sb sa := h.drw.near
/-- the mirror image exchanges the two corners -/
theorem Cor.mir (h : Cor R L a b D sb sa c μ τ β p s) : Cor R L a b (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) τ μ β s p := by
  have hN := h.near
  have hc := h.hc
  have e := (by decide : ∀ c, c < 3 → 2 - (2 - c) = c ∧ 2 - pl (2 - c) 1 = pl c 2 ∧ 2 - pl (2 - c) 2 = pl c 1 ∧ (3 - (2 - c)) % 3 = pl c 1 ∧ (3 - pl (2 - c) 1) % 3 = c ∧ (3 - pl (2 - c) 2) % 3 = pl c 2) c hc
  have i1 : 2 - pl c 1 = pl (2 - c) 2 ∧ 2 - pl c 2 = pl (2 - c) 1 := (by decide : ∀ c, c < 3 → 2 - pl c 1 = pl (2 - c) 2 ∧ 2 - pl c 2 = pl (2 - c) 1) c hc
  refine ⟨h.drw.mir, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mir_dev_a' hN (by omega), e.1]; exact h.t0
  · rw [mir_dev_a' hN (pl_lt _ _), e.2.1]; exact h.t2
  · rw [mir_dev_a' hN (pl_lt _ _), e.2.2.1]; exact h.t1
  · rw [mir_dev_b' hN (by omega), e.2.2.2.1]; exact h.u1
  · rw [mir_dev_b' hN (pl_lt _ _), e.2.2.2.2.1]; exact h.u0
  · rw [mir_dev_b' hN (pl_lt _ _), e.2.2.2.2.2]; exact h.u2
  · rw [mir_ga hN, h.hs, i1.1]
  · rw [mir_lf_a hN]; exact h.ls
  · rw [mir_ga hN, h.hp, i1.2]
  · rw [mir_rg_a hN]; exact h.lp

/-- the sizes of the groups -/
theorem Cor.sizes (h : Cor R L a b D sb sa c μ τ β p s) : gs (ga sa) c = a - 2 ∧ gs (ga sa) (pl c 1) = a ∧ gs (ga sa) (pl c 2) = a ∧ gs (gb sb) c = b - μ ∧ gs (gb sb) (pl c 1) = b - τ ∧ gs (gb sb) (pl c 2) = b - β := by
  have h1 := h.t0
  have h2 := h.t1
  have h3 := h.t2
  have h4 := h.u0
  have h5 := h.u1
  have h6 := h.u2
  unfold dev at h1 h2 h3 h4 h5 h6
  omega
/-- the number of vertices of `A_{c+2}` after `p` -/
theorem Cor.rest (h : Cor R L a b D sb sa c μ τ β p s) : rg (LA D sa) p = a - 1 := by
  have k := (ord_a (D := D) h.near.ra).size p
  have := h.lp
  rw [h.hp, h.sizes.2.2.1] at k; omega
/-- the special edges on this side -/
theorem Cor.spec (h : Cor R L a b D sb sa c μ τ β p s) {q : Fin n} (r : OL (gb sb) (ga sa) (off D sb sa) q p = true) : gb sb q = pl c 1 := by
  have ip := ol_iff r
  have jq := gb_lt sb q
  have hc := h.hc
  rw [h.hp] at ip
  have e1 : pl c 2 = (c + 2) % 3 := rfl
  have e2 : pl (gb sb q) 1 = (gb sb q + 1) % 3 := rfl
  have e3 : pl c 1 = (c + 1) % 3 := rfl
  omega
/-- the terms of a special edge -/
theorem Cor.EL_eq (h : Cor R L a b D sb sa c μ τ β p s) {q : Fin n} (r : OL (gb sb) (ga sa) (off D sb sa) q p = true) :
    EL D sb sa q p = V0 a b β + τ * (a - 1) + (2 * a - 1) * lf (LB D sb) q - 2 * (su fun w => bi (LB D sb w q) * xr (gb sb) (ga sa) (off D sb sa) w)
      - (su fun w => bi (LB D sb q w) * lam (gb sb) (ga sa) (off D sb sa) w) - su fun t => bi (LA D sa p t) * sig (gb sb) (ga sa) (off D sb sa) t := by
  have ob := ord_b (D := D) h.near.rb
  have pp := pl_12 h.hc
  have jq := h.spec r
  have s1 := ob.size q
  have s2 := h.rest
  have sz := h.sizes
  have z : (su fun t => bi (LA D sa t p) * yr (gb sb) (ga sa) (off D sb sa) t) = 0 := su_zero fun t => by
    have k := su_ge (F := fun w => bi (LA D sa w p)) (fun _ => bi_nonneg _) t
    have k0 := bi_nonneg (LA D sa t p)
    have k1 : (su fun w => bi (LA D sa w p)) = 0 := h.lp
    rw [k1] at k
    rw [show bi (LA D sa t p) = 0 by omega, Int.zero_mul]
  unfold EL HL
  rw [z, h.lp, jq, h.hp, pp.1, pp.2.1, pp.2.2.1]
  rw [jq] at s1
  rw [show gs (gb sb) (pl c 2) = b - β by omega, show gs (ga sa) c = a - 2 by omega, show gs (ga sa) (pl c 1) = a by omega, show rg (LB D sb) q = b - τ - 1 - lf (LB D sb) q by omega, s2]
  unfold V0
  generalize (su fun w => bi (LB D sb w q) * xr (gb sb) (ga sa) (off D sb sa) w) = x1
  generalize (su fun w => bi (LB D sb q w) * lam (gb sb) (ga sa) (off D sb sa) w) = x2
  generalize (su fun t => bi (LA D sa p t) * sig (gb sb) (ga sa) (off D sb sa) t) = x3
  generalize lf (LB D sb) q = l
  grind

/-- the special edges on one side, and the other wrong edges with `f = 2` between opposite groups -/
def OS (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (p : Fin m) (q : Fin n) (t : Fin m) : Bool := OL (gb sb) (ga sa) (off D sb sa) q t && decide (p = t)
def OF (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (p : Fin m) (q : Fin n) (t : Fin m) : Bool := OL (gb sb) (ga sa) (off D sb sa) q t && !decide (p = t)
theorem os_split (q : Fin n) (t : Fin m) : bi (OL (gb sb) (ga sa) (off D sb sa) q t) = bi (OS D sb sa p q t) + bi (OF D sb sa p q t) := by
  unfold OS OF; cases OL (gb sb) (ga sa) (off D sb sa) q t <;> cases decide (p = t) <;> rfl
theorem os_eb (q : Fin n) : eb (OS D sb sa p) q = bi (OL (gb sb) (ga sa) (off D sb sa) q p) := by
  unfold eb OS
  rw [su_congr fun t => (bi_and _ _).trans (Int.mul_comm _ _), su_eq p fun t => bi (OL (gb sb) (ga sa) (off D sb sa) q t)]
theorem os_ct : ct (OS D sb sa p) = su fun q => bi (OL (gb sb) (ga sa) (off D sb sa) q p) := su_congr os_eb
theorem os_sum (V : Fin n → Fin m → Int) : (su fun q => su fun t => bi (OS D sb sa p q t) * V q t) = su fun q => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * V q p := su_congr fun q => by
  unfold OS
  rw [← su_eq p fun t => bi (OL (gb sb) (ga sa) (off D sb sa) q t) * V q t]
  exact su_congr fun t => by rw [bi_and]; grind
/-- the contribution of the special edges on one side -/
def gS (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (p : Fin m) : Int := (su fun q => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * EL D sb sa q p) + side D sb sa (OS D sb sa p)
theorem gL_split : gS D sb sa p + (su fun q => su fun t => bi (OF D sb sa p q t) * EL D sb sa q t) ≤ gL D sb sa := by
  have e1 : (su fun q => su fun t => bi (OL (gb sb) (ga sa) (off D sb sa) q t) * EL D sb sa q t) = (su fun q => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * EL D sb sa q p) + su fun q => su fun t => bi (OF D sb sa p q t) * EL D sb sa q t := by
    rw [← os_sum (p := p) (EL D sb sa), ← su_add]
    refine su_congr fun q => ?_
    rw [← su_add]
    exact su_congr fun t => by rw [os_split (p := p) q t, Int.add_mul]
  have e2 : side D sb sa (OS D sb sa p) ≤ side D sb sa (OL (gb sb) (ga sa) (off D sb sa)) := by
    refine su_le fun v => su_le fun w => bi_mul_le fun _ => ?_
    have ev := edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) v
    have ew := edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) w
    have q : ∀ v, eb (OS D sb sa p) v ≤ eb (OL (gb sb) (ga sa) (off D sb sa)) v := fun v => su_le fun t => bi_le fun r => (Bool.and_eq_true_iff.1 r).1
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left (q w) ev.2.1) (Int.mul_le_mul_of_nonneg_right (q v) ew.2.2.2)
  unfold gS gL
  omega

/-- what is left of the words of `B_{c+1}`: the pairs whose second vertex has no special edge and no wrong edge to the left neighbour -/
def XT (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (a c : Nat) (p : Fin m) : Int :=
  su fun v => su fun w => bi (LB D sb v w) * (bi (Nat.beq (gb sb v) (pl c 1) && (!OL (gb sb) (ga sa) (off D sb sa) w p && decide (xl (gb sb) (ga sa) (off D sb sa) w = 0))) * XB D sb sa a v w)
theorem XT_nonneg : 0 ≤ XT D sb sa a c p := su_nonneg fun _ => su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (Int.mul_nonneg (bi_nonneg _) (XB_nonneg _ _))
/-- a vertex of `B_{c+1}` with exactly one wrong edge to the right neighbour, with `f = 2` -/
def gd (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (c : Nat) (v : Fin n) : Bool :=
  Nat.beq (gb sb v) (pl c 1) && (decide (rho (gb sb) (ga sa) (off D sb sa) v = 0) && decide (rho' (gb sb) (ga sa) (off D sb sa) v = 1))
theorem gd_iff {v : Fin n} : gd D sb sa c v = true ↔ gb sb v = pl c 1 ∧ rho (gb sb) (ga sa) (off D sb sa) v = 0 ∧ rho' (gb sb) (ga sa) (off D sb sa) v = 1 := by
  unfold gd; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff]
/-- the wrong edges of `w` to the left neighbour in a quadratic form -/
def qd (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (w : Fin n) : Int :=
  lam (gb sb) (ga sa) (off D sb sa) w * lam (gb sb) (ga sa) (off D sb sa) w + lam' (gb sb) (ga sa) (off D sb sa) w * lam' (gb sb) (ga sa) (off D sb sa) w + lam (gb sb) (ga sa) (off D sb sa) w * lam' (gb sb) (ga sa) (off D sb sa) w
theorem qd_nonneg (w : Fin n) : 0 ≤ qd D sb sa w := by
  have e := edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) w
  have h1 := mul_self_nonneg (lam (gb sb) (ga sa) (off D sb sa) w)
  have h2 := mul_self_nonneg (lam' (gb sb) (ga sa) (off D sb sa) w)
  have h3 := Int.mul_nonneg e.2.2.1 e.2.2.2
  unfold qd; omega
/-- another part of the words of `B_{c+1}` that is left: the pairs whose first vertex is one of the vertices `gd` -/
def XY (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (c : Nat) : Int :=
  su fun v => su fun w => bi (LB D sb v w) * (bi (gd D sb sa c v) * (4 * qd D sb sa w))
theorem XY_nonneg : 0 ≤ XY D sb sa c := su_nonneg fun _ => su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (Int.mul_nonneg (bi_nonneg _) (Int.mul_nonneg (by decide) (qd_nonneg _)))
/-- the word of a vertex with exactly one wrong edge to the right neighbour, with `f = 2` -/
theorem word_good (y y' : Int) : wt3 (0 - (0 + 1) + y') (0 + 0 + y) (-2 - (y' + y) + 1) = 4 * (y * y + y' * y' + y * y') + 4 * y := by unfold wt3; grind
/-- the words of the vertices of `B_{c+1}` -/
theorem Cor.XB1 (h : Cor R L a b D sb sa c μ τ β p s) {v w : Fin n} (r : LB D sb v w = true) (jv : gb sb v = pl c 1) : XB D sb sa a v w =
    wt3 (0 - (rho (gb sb) (ga sa) (off D sb sa) v + rho' (gb sb) (ga sa) (off D sb sa) v) + lam' (gb sb) (ga sa) (off D sb sa) w) (0 + rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w)
      (-2 - (lam' (gb sb) (ga sa) (off D sb sa) w + lam (gb sb) (ga sa) (off D sb sa) w) + rho' (gb sb) (ga sa) (off D sb sa) v) := by
  have pp := pl_12 h.hc
  rw [h.near.XB_eq r, jv, pp.1, pp.2.1, h.t0, h.t1, h.t2]
/-- the numbers for `Cor.side_ge` -/
theorem side_num {a k W C2 : Int} (ha : 2 ≤ a) (e : k * k = k + 2 * C2) (hW : C2 ≤ W) : (a - 1) * (k * k - k) ≤ (2 * a - 1) * W - (C2 + (a + 1) * (W - C2)) := by
  have p := Int.mul_nonneg (by omega : 0 ≤ a - 2) (by omega : 0 ≤ W - C2)
  rw [e]; grind
/-- **The contribution of the special edges on one side.** There are `k` of them, and they end at arbitrary vertices of `B_{c+1}`. -/
theorem Cor.side_ge (h : Cor R L a b D sb sa c μ τ β p s) {k : Int} (hk : k = ct (OS D sb sa p)) :
    4 * (k * (V0 a b β + τ * (a - 1))) + 4 * ((a - 1) * (k * k - k)) + XT D sb sa a c p + XY D sb sa c ≤ 4 * gS D sb sa p + SXB D sb sa a (pl c 1) + 4 * (k * su fun t => bi (LA D sa p t) * sig (gb sb) (ga sa) (off D sb sa) t) := by
  have ob := ord_b (D := D) h.near.rb
  have z := h.drw.reg.sizes
  have pp := pl_12 h.hc
  rw [os_ct] at hk
  obtain ⟨J, hJ⟩ : ∃ J : Fin n → Bool, J = fun q => OL (gb sb) (ga sa) (off D sb sa) q p := ⟨_, rfl⟩
  have jq : ∀ q, J q = true → gb sb q = pl c 1 := fun q r => h.spec (by rw [hJ] at r; exact r)
  have hk : k = su fun q => bi (J q) := by rw [hJ]; exact hk
  -- the number of pairs of special edges
  have sq := pairs_in ob J (pl c 1) jq
  rw [← hk] at sq
  have pr : (su fun v => su fun w => bi (LB D sb v w) * bi (J v && J w)) ≤ su fun q => bi (J q) * lf (LB D sb) q := by
    rw [← lf_pairs]
    exact su_le fun v => su_le fun w => bi_mul_le fun _ => by rw [bi_and]; have := Int.mul_le_mul_of_nonneg_right (bi_01 (J v)).2 (bi_nonneg (J w)); omega
  have num := side_num (a := a) (by omega) sq pr
  -- all pairs
  have key : 0 ≤ su fun v => su fun w => bi (LB D sb v w) * (4 * (bi (J v) * (lam' (gb sb) (ga sa) (off D sb sa) w - lam (gb sb) (ga sa) (off D sb sa) w) - bi (J w) * (2 * rho (gb sb) (ga sa) (off D sb sa) v + rho' (gb sb) (ga sa) (off D sb sa) v))
      + bi (Nat.beq (gb sb v) (pl c 1)) * XB D sb sa a v w + 4 * (bi (J v && J w) + (a + 1) * (bi (J w) - bi (J v && J w)))
        - bi (Nat.beq (gb sb v) (pl c 1) && (!J w && decide (xl (gb sb) (ga sa) (off D sb sa) w = 0))) * XB D sb sa a v w - bi (gd D sb sa c v) * (4 * qd D sb sa w)) := by
    refine su_nonneg fun v => su_nonneg fun w => bi_mul_nonneg fun r => ?_
    have ev := edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) v
    have ew := edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) w
    have n0 := XB_nonneg (D := D) (sb := sb) (sa := sa) (a := a) v w
    cases gv : gd D sb sa c v
    case true =>
      -- the vertices with exactly one wrong edge to the right neighbour
      obtain ⟨jv, v1, v2⟩ := gd_iff.1 gv
      have x := h.XB1 r jv
      rw [v1, v2, word_good] at x
      have q0 := qd_nonneg (D := D) (sb := sb) (sa := sa) w
      have qe : qd D sb sa w = lam (gb sb) (ga sa) (off D sb sa) w * lam (gb sb) (ga sa) (off D sb sa) w + lam' (gb sb) (ga sa) (off D sb sa) w * lam' (gb sb) (ga sa) (off D sb sa) w + lam (gb sb) (ga sa) (off D sb sa) w * lam' (gb sb) (ga sa) (off D sb sa) w := rfl
      rw [← qe] at x
      have z : xl (gb sb) (ga sa) (off D sb sa) w = 0 → qd D sb sa w = 0 ∧ lam (gb sb) (ga sa) (off D sb sa) w = 0 ∧ lam' (gb sb) (ga sa) (off D sb sa) w = 0 := fun g => by
        have e := no_edges.2 g
        rw [qe, e.1, e.2]; exact ⟨rfl, rfl, rfl⟩
      rw [jv, Nat.beq_refl, v1, v2, x]
      cases J v <;> cases J w <;> by_cases g : xl (gb sb) (ga sa) (off D sb sa) w = 0
      all_goals first | rw [decide_eq_true g, (z g).1, (z g).2.1, (z g).2.2] | rw [decide_eq_false g]
      all_goals simp only [Bool.and_false, Bool.and_true, Bool.not_true, Bool.not_false, bi_false (p := false) rfl, bi_true (p := true) rfl, Int.zero_mul, Int.one_mul]
      all_goals omega
    rw [bi_false (p := false) rfl, Int.zero_mul, Int.sub_zero]
    cases e1 : J v
    · cases e2 : J w
      · have n1 := Int.mul_le_mul_of_nonneg_right (bi_le (p := Nat.beq (gb sb v) (pl c 1) && (!false && decide (xl (gb sb) (ga sa) (off D sb sa) w = 0))) (q := Nat.beq (gb sb v) (pl c 1)) fun r => (Bool.and_eq_true_iff.1 r).1) n0
        simp only [Bool.false_and, bi_false (p := false) rfl, Int.zero_mul]
        omega
      · have jv : gb sb v = pl c 1 := (ob.grp v w r).trans (jq w e2)
        have small : lam' (gb sb) (ga sa) (off D sb sa) w ≤ a := by
          have k1 : lam' (gb sb) (ga sa) (off D sb sa) w ≤ gs (ga sa) (pl (gb sb w) 2) := su_le fun t => bi_le fun q => (Bool.and_eq_true_iff.1 q).1
          rw [jq w e2, pp.2.1, h.sizes.1] at k1; omega
        have := word_two (rho (gb sb) (ga sa) (off D sb sa) v) (rho' (gb sb) (ga sa) (off D sb sa) v) (lam (gb sb) (ga sa) (off D sb sa) w) (lam' (gb sb) (ga sa) (off D sb sa) w)
        rw [h.XB1 r jv, jv, Nat.beq_refl]
        simp only [Bool.false_and, Bool.and_false, Bool.not_true, bi_false (p := false) rfl, bi_true (p := true) rfl, Int.zero_mul, Int.one_mul]
        omega
    · have jv := jq v e1
      cases e2 : J w
      · rw [jv, Nat.beq_refl]
        by_cases g : xl (gb sb) (ga sa) (off D sb sa) w = 0
        · have ew := no_edges.2 g
          rw [decide_eq_true g, ew.1, ew.2]
          simp only [Bool.and_false, Bool.not_false, Bool.and_true, bi_false (p := false) rfl, bi_true (p := true) rfl, Int.zero_mul, Int.one_mul]
          omega
        · rw [decide_eq_false g, h.XB1 r jv]
          have := word_one (rho' (gb sb) (ga sa) (off D sb sa) v) (lam (gb sb) (ga sa) (off D sb sa) w) (lam' (gb sb) (ga sa) (off D sb sa) w) ev.1
          simp only [Bool.and_false, bi_false (p := false) rfl, bi_true (p := true) rfl, Int.zero_mul, Int.one_mul]
          omega
      · rw [h.XB1 r jv, jv, Nat.beq_refl]
        have := word_two (rho (gb sb) (ga sa) (off D sb sa) v) (rho' (gb sb) (ga sa) (off D sb sa) v) (lam (gb sb) (ga sa) (off D sb sa) w) (lam' (gb sb) (ga sa) (off D sb sa) w)
        simp only [Bool.and_true, Bool.not_true, Bool.false_and, Bool.and_false, bi_false (p := false) rfl, bi_true (p := true) rfl, Int.zero_mul, Int.one_mul]
        omega
  -- the terms of the special edges
  have e3 : (su fun q => bi (J q) * EL D sb sa q p) = k * (V0 a b β + τ * (a - 1)) + (2 * a - 1) * (su fun q => bi (J q) * lf (LB D sb) q)
      - (su fun v => su fun w => bi (LB D sb v w) * (bi (J w) * (2 * xr (gb sb) (ga sa) (off D sb sa) v))) - (su fun v => su fun w => bi (LB D sb v w) * (bi (J v) * lam (gb sb) (ga sa) (off D sb sa) w))
      - k * su fun t => bi (LA D sa p t) * sig (gb sb) (ga sa) (off D sb sa) t := by
    rw [su_comm fun v w => bi (LB D sb v w) * (bi (J w) * (2 * xr (gb sb) (ga sa) (off D sb sa) v)), hk, ← su_smul', ← su_smul', ← su_smul, ← su_add, ← su_sub, ← su_sub, ← su_sub]
    refine su_congr fun q => ?_
    have f1 : (su fun v => bi (LB D sb v q) * (bi (J q) * (2 * xr (gb sb) (ga sa) (off D sb sa) v))) = bi (J q) * (2 * su fun v => bi (LB D sb v q) * xr (gb sb) (ga sa) (off D sb sa) v) := by
      rw [← su_smul, ← su_smul]; exact su_congr fun v => by grind
    have f2 : (su fun w => bi (LB D sb q w) * (bi (J q) * lam (gb sb) (ga sa) (off D sb sa) w)) = bi (J q) * su fun w => bi (LB D sb q w) * lam (gb sb) (ga sa) (off D sb sa) w := by
      rw [← su_smul]; exact su_congr fun v => by grind
    rw [f1, f2]
    cases r : J q
    · simp only [bi_false (p := false) rfl, Int.zero_mul, Int.mul_zero]; rfl
    · rw [h.EL_eq (by rw [hJ] at r; exact r)]
      simp only [bi_true (p := true) rfl, Int.one_mul]
  have e4 : side D sb sa (OS D sb sa p) = su fun v => su fun w => bi (LB D sb v w) * (rho' (gb sb) (ga sa) (off D sb sa) v * bi (J w) + bi (J v) * lam' (gb sb) (ga sa) (off D sb sa) w) :=
    su_congr fun v => su_congr fun w => by rw [os_eb, os_eb, hJ]
  have e5 : (su fun v => su fun w => bi (LB D sb v w) * (4 * (bi (J v) * (lam' (gb sb) (ga sa) (off D sb sa) w - lam (gb sb) (ga sa) (off D sb sa) w) - bi (J w) * (2 * rho (gb sb) (ga sa) (off D sb sa) v + rho' (gb sb) (ga sa) (off D sb sa) v))
      + bi (Nat.beq (gb sb v) (pl c 1)) * XB D sb sa a v w + 4 * (bi (J v && J w) + (a + 1) * (bi (J w) - bi (J v && J w)))
        - bi (Nat.beq (gb sb v) (pl c 1) && (!J w && decide (xl (gb sb) (ga sa) (off D sb sa) w = 0))) * XB D sb sa a v w - bi (gd D sb sa c v) * (4 * qd D sb sa w))) =
      4 * side D sb sa (OS D sb sa p) - 4 * (su fun v => su fun w => bi (LB D sb v w) * (bi (J w) * (2 * xr (gb sb) (ga sa) (off D sb sa) v))) - 4 * (su fun v => su fun w => bi (LB D sb v w) * (bi (J v) * lam (gb sb) (ga sa) (off D sb sa) w))
        + SXB D sb sa a (pl c 1) + 4 * ((su fun v => su fun w => bi (LB D sb v w) * bi (J v && J w)) + (a + 1) * ((su fun q => bi (J q) * lf (LB D sb) q) - su fun v => su fun w => bi (LB D sb v w) * bi (J v && J w))) - XT D sb sa a c p - XY D sb sa c := by
    rw [e4, ← lf_pairs]
    unfold SXB XT XY
    rw [← su_sub, ← su_smul, ← su_smul, ← su_smul, ← su_smul, ← su_add, ← su_smul, ← su_sub, ← su_sub, ← su_add, ← su_add, ← su_sub, ← su_sub]
    refine su_congr fun v => ?_
    rw [← su_sub, ← su_smul, ← su_smul, ← su_smul, ← su_smul, ← su_add, ← su_smul, ← su_sub, ← su_sub, ← su_add, ← su_add, ← su_sub, ← su_sub]
    refine su_congr fun w => ?_
    rw [xr_eq (off_lt D sb sa) v, show J w = OL (gb sb) (ga sa) (off D sb sa) w p from congrFun hJ w]
    grind
  rw [e5] at key
  have e6 : gS D sb sa p = (su fun q => bi (J q) * EL D sb sa q p) + side D sb sa (OS D sb sa p) := by unfold gS; rw [hJ]
  rw [e6, e3]
  omega
/-- the sizes of the groups and the correction term -/
theorem Cor.sum (h : Cor R L a b D sb sa c μ τ β p s) : μ + τ + β = 3 * b - n := by
  have sY := rot3 (dev (gb sb) b) h.hc
  rw [dev_sum (gb_lt sb) b, h.u0, h.u1, h.u2] at sY
  omega
theorem Cor.corr_eq (h : Cor R L a b D sb sa c μ τ β p s) : (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) = 2 * (μ * μ + τ * τ + β * β - (3 * b - n)) := by
  have hc := h.hc
  have hm := h.drw.hm
  have e1 : sqd (ga sa) a = dev (ga sa) a c * dev (ga sa) a c + dev (ga sa) a (pl c 1) * dev (ga sa) a (pl c 1) + dev (ga sa) a (pl c 2) * dev (ga sa) a (pl c 2) := (rot3 (fun j => dev (ga sa) a j * dev (ga sa) a j) hc).symm
  have e2 : sqd (gb sb) b = dev (gb sb) b c * dev (gb sb) b c + dev (gb sb) b (pl c 1) * dev (gb sb) b (pl c 1) + dev (gb sb) b (pl c 2) * dev (gb sb) b (pl c 2) := (rot3 (fun j => dev (gb sb) b j * dev (gb sb) b j) hc).symm
  rw [e1, e2, h.t0, h.t1, h.t2, h.u0, h.u1, h.u2, Int.neg_mul_neg μ, Int.neg_mul_neg τ, Int.neg_mul_neg β]
  have : (-2 * -2 + 0 * 0 + 0 * 0 - (3 * (a : Int) - m)) = 2 := by omega
  rw [this]
end
end BookCrossing.Stable
