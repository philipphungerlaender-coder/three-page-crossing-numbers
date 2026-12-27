import BookCrossing.Lower.Mir
/-!
# One side of the main case

We consider the wrong edges between opposite groups with `f = 2` in the main case. All of them belong to the first vertex `p` of `A_{c+2}`.
`Main.gL_eq` gives their contribution exactly. `Main.side_exact` is a lower bound if their other ends are the first vertices of `B_{c+1}`, `Main.side_rough` is one for the general case.
The mirror image (`Main.mir`) gives the same for the other side.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- a sum with at most one term -/
theorem only {m : Nat} {P : Fin m → Bool} {p1 : Fin m} (h : ∀ p, P p = true → p = p1) (F : Fin m → Int) : (su fun p => bi (P p) * F p) = bi (P p1) * F p1 := by
  rw [← su_eq p1 fun p => bi (P p) * F p]
  refine su_congr fun p => ?_
  cases r : P p
  · rw [bi_false (p := false) rfl, Int.zero_mul, Int.mul_zero]
  · rw [h p r, bi_true (decide_eq_true rfl), Int.one_mul]
/-- few vertices with a small rank -/
theorem absorb {n : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool} (o : Ord J R) (c : Nat) (X Y : Fin n → Int) {N0 E : Int} (hN : 0 ≤ N0) (hE : 0 ≤ E)
    (h1 : ∀ w, J w = c → N0 ≤ lf R w → X w ≤ Y w) (h2 : ∀ w, J w = c → lf R w < N0 → X w ≤ Y w + E) :
    (su fun w => bi (Nat.beq (J w) c) * X w) ≤ (su fun w => bi (Nat.beq (J w) c) * Y w) + 2 * N0 * E := by
  have k : (su fun w => bi (Nat.beq (J w) c) * X w) ≤ (su fun w => bi (Nat.beq (J w) c) * Y w) + su fun w => bi (Nat.beq (J w) c && decide (lf R w < N0)) * E := by
    rw [← su_add]
    refine su_le fun w => ?_
    cases e : Nat.beq (J w) c
    · simp only [Bool.false_and, bi_false (p := false) rfl, Int.zero_mul]; decide
    · by_cases g : lf R w < N0
      · rw [decide_eq_true g]
        simp only [Bool.true_and, bi_true (p := true) rfl, Int.one_mul]
        exact h2 w (beq_iff.1 e) g
      · rw [decide_eq_false g]
        simp only [Bool.and_false, bi_false (p := false) rfl, bi_true (p := true) rfl, Int.one_mul, Int.zero_mul, Int.add_zero]
        exact h1 w (beq_iff.1 e) (by omega)
  rw [su_smul'] at k
  exact Int.le_trans k (Int.add_le_add_left (Int.mul_le_mul_of_nonneg_right (o.few_lt c hN) hE) _)

/-! ## Numbers -/
/-- the value of the first wrong edge at the corner -/
def V0 (a b β : Int) : Int := -b + a * (1 - β) + 2 * β - 1
/-- a pair of vertices of `B_{c+1}`: both have a wrong edge to the opposite group -/
theorem word_two (r r' l l' : Int) : 4 * (l - l' + (2 * r + r' - 1)) ≤ wt3 (0 - (r + r') + l') (0 + r + l) (-2 - (l' + l) + r') := by
  have h1 := mul_succ_nonneg (0 - (r + r') + l' + 1)
  have h2 := mul_succ_nonneg (r + l - 1)
  have h3 := mul_succ_nonneg (-2 - (l' + l) + r')
  unfold wt3; grind
/-- a pair of vertices of `B_{c+1}`: only the first one has a wrong edge to the opposite group -/
theorem word_one {r : Int} (r' l l' : Int) (hr : 0 ≤ r) : 4 * l ≤ wt3 (0 - (r + r') + l') (0 + r + l) (-2 - (l' + l) + r') := by
  have h1 := mul_succ_nonneg (0 - (r + r') + l')
  have h2 := mul_succ_nonneg (r + l - 1)
  have h3 := mul_succ_nonneg (-2 - (l' + l) + r')
  unfold wt3; grind
theorem word_lam {r l : Int} (r' l' : Int) (hr : 0 ≤ r) (hl : 0 ≤ l) : 2 * (l * (l + 1)) ≤ wt3 (0 - (r + r') + l') (0 + r + l) (-2 - (l' + l) + r') := by
  have h1 := mul_succ_nonneg (0 - (r + r') + l')
  have h2 := Int.mul_nonneg hr (by omega : 0 ≤ r + 2 * l + 1)
  have h3 := mul_succ_nonneg (-2 - (l' + l) + r')
  unfold wt3; grind

section
variable {m n L a b : Nat} {C : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int}

/-- the mirror image of the main case -/
theorem Main.mir (h : Main C L a b D sb sa c μ τ β) : Main C L a b (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) τ μ β := by
  have hN := h.few.near
  have hc := h.hc
  have e := (by decide : ∀ c, c < 3 → 2 - (2 - c) = c ∧ 2 - pl (2 - c) 1 = pl c 2 ∧ 2 - pl (2 - c) 2 = pl c 1 ∧ (3 - (2 - c)) % 3 = pl c 1 ∧ (3 - pl (2 - c) 1) % 3 = c ∧ (3 - pl (2 - c) 2) % 3 = pl c 2) c hc
  have e2 := (by decide : ∀ c, c < 3 → (3 - pl c 1) % 3 = 2 - c ∧ (3 - c) % 3 = pl (2 - c) 1) c hc
  refine ⟨h.few.mir, by omega, ?_, ?_, ?_, ?_, ?_, ?_, h.hτ, h.hμ, h.hβ, fun q p r => ?_, fun q p r => ?_⟩
  · rw [mir_dev_a' hN (by omega), e.1]; exact h.t0
  · rw [mir_dev_a' hN (pl_lt _ _), e.2.1]; exact h.t2
  · rw [mir_dev_a' hN (pl_lt _ _), e.2.2.1]; exact h.t1
  · rw [mir_dev_b' hN (by omega), e.2.2.2.1]; exact h.u1
  · rw [mir_dev_b' hN (pl_lt _ _), e.2.2.2.2.1]; exact h.u0
  · rw [mir_dev_b' hN (pl_lt _ _), e.2.2.2.2.2]; exact h.u2
  · rw [mir_OL hN] at r
    have k := h.hO' q p r
    rw [mir_gb hN, mir_lf_a hN, k.1]; exact ⟨e2.2, k.2⟩
  · rw [mir_OR hN] at r
    have k := h.hO q p r
    rw [mir_gb hN, mir_rg_a hN, k.1]; exact ⟨e2.1, k.2⟩

/-- the first vertex of `A_{c+2}` -/
theorem Main.first (h : Main C L a b D sb sa c μ τ β) (ha : 1 ≤ a) : ∃ p, ga sa p = pl c 2 ∧ lf (LA D sa) p = 0 := by
  have e := h.t2
  unfold dev gs at e
  obtain ⟨v, hv⟩ := su_exists (P := fun s => Nat.beq (ga sa s) (pl c 2)) (by omega)
  obtain ⟨p, h1, h2⟩ := (ord_a (D := D) h.few.near.ra).exists_first v
  exact ⟨p, by rw [h1, beq_iff.1 hv], h2⟩
/-- all wrong edges with `f = 2` between opposite groups belong to this vertex -/
theorem Main.ol_first (h : Main C L a b D sb sa c μ τ β) {p1 : Fin m} (hp : ga sa p1 = pl c 2) (lp : lf (LA D sa) p1 = 0) {q : Fin n} {p : Fin m} (r : OL (gb sb) (ga sa) (off D sb sa) q p = true) : p = p1 := by
  have k := h.hO q p r
  exact (ord_a (D := D) h.few.near.ra).first_unique lp (by rw [ol_iff r, k.1, hp, (pl_12 h.hc).1]) k.2

/-- the terms of a wrong edge between opposite groups in the main case -/
theorem Main.EL_eq (h : Main C L a b D sb sa c μ τ β) {q : Fin n} {p : Fin m} (r : OL (gb sb) (ga sa) (off D sb sa) q p = true) :
    EL D sb sa q p = V0 a b β + τ * (a - 1) + (2 * a - 1) * lf (LB D sb) q - 2 * (su fun w => bi (LB D sb w q) * xr (gb sb) (ga sa) (off D sb sa) w)
      - (su fun w => bi (LB D sb q w) * lam (gb sb) (ga sa) (off D sb sa) w) - su fun t => bi (LA D sa p t) * sig (gb sb) (ga sa) (off D sb sa) t := by
  have ob := ord_b (D := D) h.few.near.rb
  have oa := ord_a (D := D) h.few.near.ra
  have pp := pl_12 h.hc
  obtain ⟨jq, lp⟩ := h.hO q p r
  have ip := ol_iff r
  rw [jq, pp.1] at ip
  have s1 := ob.size q
  have s2 := oa.size p
  have t0 := h.t0
  have t1 := h.t1
  have t2 := h.t2
  have u1 := h.u1
  have u2 := h.u2
  unfold dev at t0 t1 t2 u1 u2
  have z : (su fun t => bi (LA D sa t p) * yr (gb sb) (ga sa) (off D sb sa) t) = 0 := su_zero fun t => by
    have k := su_ge (F := fun w => bi (LA D sa w p)) (fun _ => bi_nonneg _) t
    have k0 := bi_nonneg (LA D sa t p)
    have k1 : (su fun w => bi (LA D sa w p)) = 0 := lp
    rw [k1] at k
    rw [show bi (LA D sa t p) = 0 by omega, Int.zero_mul]
  unfold EL HL
  rw [z, lp, jq, pp.1, pp.2.1]
  rw [jq] at s1
  rw [ip] at s2
  rw [show gs (gb sb) (pl c 2) = b - β by omega, show gs (ga sa) c = a - 2 by omega, show gs (ga sa) (pl c 1) = a by omega, show rg (LB D sb) q = b - τ - 1 - lf (LB D sb) q by omega, show rg (LA D sa) p = a - 1 by omega]
  unfold V0
  generalize (su fun w => bi (LB D sb w q) * xr (gb sb) (ga sa) (off D sb sa) w) = x1
  generalize (su fun w => bi (LB D sb q w) * lam (gb sb) (ga sa) (off D sb sa) w) = x2
  generalize (su fun t => bi (LA D sa p t) * sig (gb sb) (ga sa) (off D sb sa) t) = x3
  generalize lf (LB D sb) q = l
  grind

/-- **The contribution of one side.** -/
theorem Main.gL_eq (h : Main C L a b D sb sa c μ τ β) {p1 : Fin m} (hp : ga sa p1 = pl c 2) (lp : lf (LA D sa) p1 = 0) :
    gL D sb sa = ct (OL (gb sb) (ga sa) (off D sb sa)) * (V0 a b β + τ * (a - 1)) + (2 * a - 1) * (su fun q => bi (OL (gb sb) (ga sa) (off D sb sa) q p1) * lf (LB D sb) q)
      + (su fun v => su fun w => bi (LB D sb v w) * (bi (OL (gb sb) (ga sa) (off D sb sa) v p1) * (lam' (gb sb) (ga sa) (off D sb sa) w - lam (gb sb) (ga sa) (off D sb sa) w)
          - bi (OL (gb sb) (ga sa) (off D sb sa) w p1) * (2 * rho (gb sb) (ga sa) (off D sb sa) v + rho' (gb sb) (ga sa) (off D sb sa) v)))
      - ct (OL (gb sb) (ga sa) (off D sb sa)) * su fun t => bi (LA D sa p1 t) * sig (gb sb) (ga sa) (off D sb sa) t := by
  have o1 := fun q => only (P := fun p => OL (gb sb) (ga sa) (off D sb sa) q p) (p1 := p1) (fun p r => h.ol_first hp lp r)
  have e1 : ∀ q, eb (OL (gb sb) (ga sa) (off D sb sa)) q = bi (OL (gb sb) (ga sa) (off D sb sa) q p1) := fun q => by
    have := o1 q fun _ => 1
    simp only [Int.mul_one] at this; exact this
  have e2 : ct (OL (gb sb) (ga sa) (off D sb sa)) = su fun q => bi (OL (gb sb) (ga sa) (off D sb sa) q p1) := su_congr e1
  have e3 : ∀ q, (su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * EL D sb sa q p) = bi (OL (gb sb) (ga sa) (off D sb sa) q p1) * (V0 a b β + τ * (a - 1))
      + (2 * a - 1) * (bi (OL (gb sb) (ga sa) (off D sb sa) q p1) * lf (LB D sb) q) - (su fun v => bi (LB D sb v q) * (bi (OL (gb sb) (ga sa) (off D sb sa) q p1) * (2 * xr (gb sb) (ga sa) (off D sb sa) v)))
      - (su fun w => bi (LB D sb q w) * (bi (OL (gb sb) (ga sa) (off D sb sa) q p1) * lam (gb sb) (ga sa) (off D sb sa) w))
      - bi (OL (gb sb) (ga sa) (off D sb sa) q p1) * su fun t => bi (LA D sa p1 t) * sig (gb sb) (ga sa) (off D sb sa) t := fun q => by
    rw [o1 q]
    have f1 : (su fun v => bi (LB D sb v q) * (bi (OL (gb sb) (ga sa) (off D sb sa) q p1) * (2 * xr (gb sb) (ga sa) (off D sb sa) v))) =
        bi (OL (gb sb) (ga sa) (off D sb sa) q p1) * (2 * su fun v => bi (LB D sb v q) * xr (gb sb) (ga sa) (off D sb sa) v) := by
      rw [← su_smul, ← su_smul]; exact su_congr fun v => by grind
    have f2 : (su fun w => bi (LB D sb q w) * (bi (OL (gb sb) (ga sa) (off D sb sa) q p1) * lam (gb sb) (ga sa) (off D sb sa) w)) =
        bi (OL (gb sb) (ga sa) (off D sb sa) q p1) * su fun w => bi (LB D sb q w) * lam (gb sb) (ga sa) (off D sb sa) w := by
      rw [← su_smul]; exact su_congr fun v => by grind
    rw [f1, f2]
    cases r : OL (gb sb) (ga sa) (off D sb sa) q p1
    · simp only [bi_false (p := false) rfl, Int.zero_mul, Int.mul_zero]; rfl
    · rw [h.EL_eq r]
      simp only [bi_true (p := true) rfl, Int.one_mul]
  have e4 : (su fun q => su fun v => bi (LB D sb v q) * (bi (OL (gb sb) (ga sa) (off D sb sa) q p1) * (2 * xr (gb sb) (ga sa) (off D sb sa) v))) =
      su fun v => su fun w => bi (LB D sb v w) * (bi (OL (gb sb) (ga sa) (off D sb sa) w p1) * (2 * xr (gb sb) (ga sa) (off D sb sa) v)) :=
    su_comm fun q v => bi (LB D sb v q) * (bi (OL (gb sb) (ga sa) (off D sb sa) q p1) * (2 * xr (gb sb) (ga sa) (off D sb sa) v))
  have e5 : (su fun v => su fun w => bi (LB D sb v w) * (bi (OL (gb sb) (ga sa) (off D sb sa) v p1) * (lam' (gb sb) (ga sa) (off D sb sa) w - lam (gb sb) (ga sa) (off D sb sa) w)
          - bi (OL (gb sb) (ga sa) (off D sb sa) w p1) * (2 * rho (gb sb) (ga sa) (off D sb sa) v + rho' (gb sb) (ga sa) (off D sb sa) v))) =
      side D sb sa (OL (gb sb) (ga sa) (off D sb sa)) - (su fun v => su fun w => bi (LB D sb v w) * (bi (OL (gb sb) (ga sa) (off D sb sa) w p1) * (2 * xr (gb sb) (ga sa) (off D sb sa) v)))
        - su fun v => su fun w => bi (LB D sb v w) * (bi (OL (gb sb) (ga sa) (off D sb sa) v p1) * lam (gb sb) (ga sa) (off D sb sa) w) := by
    unfold side
    rw [← su_sub, ← su_sub]
    refine su_congr fun v => ?_
    rw [← su_sub, ← su_sub]
    refine su_congr fun w => ?_
    rw [e1, e1, xr_eq (off_lt D sb sa) v]
    grind
  unfold gL
  rw [su_congr e3, su_sub, su_sub, su_sub, su_add, su_smul', su_smul, su_smul', e4, e5, ← e2]
  omega

/-- the words of the vertices of `B_{c+1}` -/
theorem Main.XB1 (h : Main C L a b D sb sa c μ τ β) {v w : Fin n} (r : LB D sb v w = true) (jv : gb sb v = pl c 1) : XB D sb sa a v w =
    wt3 (0 - (rho (gb sb) (ga sa) (off D sb sa) v + rho' (gb sb) (ga sa) (off D sb sa) v) + lam' (gb sb) (ga sa) (off D sb sa) w) (0 + rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w)
      (-2 - (lam' (gb sb) (ga sa) (off D sb sa) w + lam (gb sb) (ga sa) (off D sb sa) w) + rho' (gb sb) (ga sa) (off D sb sa) v) := by
  have pp := pl_12 h.hc
  rw [h.few.near.XB_eq r, jv, pp.1, pp.2.1, h.t0, h.t1, h.t2]
/-- the vertices with a wrong edge to the opposite group have different ranks -/
theorem Main.rank (h : Main C L a b D sb sa c μ τ β) {p1 : Fin m} (hp : ga sa p1 = pl c 2) (lp : lf (LA D sa) p1 = 0) :
    ct (OL (gb sb) (ga sa) (off D sb sa)) * ct (OL (gb sb) (ga sa) (off D sb sa)) ≤
      2 * (su fun q => bi (OL (gb sb) (ga sa) (off D sb sa) q p1) * lf (LB D sb) q) + ct (OL (gb sb) (ga sa) (off D sb sa)) := by
  have e2 : ct (OL (gb sb) (ga sa) (off D sb sa)) = su fun q => bi (OL (gb sb) (ga sa) (off D sb sa) q p1) := su_congr fun q => by
    have := only (P := fun p => OL (gb sb) (ga sa) (off D sb sa) q p) (p1 := p1) (fun p r => h.ol_first hp lp r) fun _ => 1
    simp only [Int.mul_one] at this; exact this
  have k := (ord_b (D := D) h.few.near.rb).rank (fun q => OL (gb sb) (ga sa) (off D sb sa) q p1) (pl c 1) fun q r => (h.hO q p1 r).1
  have e3 : (su fun w => bi (OL (gb sb) (ga sa) (off D sb sa) w p1) * (2 * lf (LB D sb) w + 1)) =
      2 * (su fun q => bi (OL (gb sb) (ga sa) (off D sb sa) q p1) * lf (LB D sb) q) + su fun q => bi (OL (gb sb) (ga sa) (off D sb sa) q p1) := by
    rw [← su_smul, ← su_add]; exact su_congr fun q => by grind
  rw [e3, ← e2] at k
  exact k
theorem lf_pairs {n : Nat} {R : Fin n → Fin n → Bool} (E : Fin n → Int) : (su fun v => su fun w => bi (R v w) * E w) = su fun q => E q * lf R q := by
  rw [← lf_sum]; exact su_congr fun q => Int.mul_comm _ _

/-- **One side**, if the wrong edges end at the first vertices of `B_{c+1}`. -/
theorem Main.side_exact (h : Main C L a b D sb sa c μ τ β) {p1 : Fin m} (hp : ga sa p1 = pl c 2) (lp : lf (LA D sa) p1 = 0)
    (hQ : ∀ v w, LB D sb v w = true → OL (gb sb) (ga sa) (off D sb sa) w p1 = true → OL (gb sb) (ga sa) (off D sb sa) v p1 = true) :
    4 * (ct (OL (gb sb) (ga sa) (off D sb sa)) * (V0 a b β + τ * (a - 1))) + 4 * ((2 * a - 2) * (su fun q => bi (OL (gb sb) (ga sa) (off D sb sa) q p1) * lf (LB D sb) q)) ≤
      4 * gL D sb sa + SXB D sb sa a (pl c 1) + 4 * (ct (OL (gb sb) (ga sa) (off D sb sa)) * su fun t => bi (LA D sa p1 t) * sig (gb sb) (ga sa) (off D sb sa) t) := by
  have g := h.gL_eq hp lp
  have key : 0 ≤ su fun v => su fun w => bi (LB D sb v w) * (4 * (bi (OL (gb sb) (ga sa) (off D sb sa) v p1) * (lam' (gb sb) (ga sa) (off D sb sa) w - lam (gb sb) (ga sa) (off D sb sa) w)
          - bi (OL (gb sb) (ga sa) (off D sb sa) w p1) * (2 * rho (gb sb) (ga sa) (off D sb sa) v + rho' (gb sb) (ga sa) (off D sb sa) v)) + bi (Nat.beq (gb sb v) (pl c 1)) * XB D sb sa a v w
          + 4 * bi (OL (gb sb) (ga sa) (off D sb sa) w p1)) := by
    refine su_nonneg fun v => su_nonneg fun w => bi_mul_nonneg fun r => ?_
    cases e1 : OL (gb sb) (ga sa) (off D sb sa) v p1
    · cases e2 : OL (gb sb) (ga sa) (off D sb sa) w p1
      · simp only [bi_false (p := false) rfl, Int.zero_mul]
        have := Int.mul_nonneg (bi_nonneg (Nat.beq (gb sb v) (pl c 1))) (XB_nonneg (D := D) (sb := sb) (sa := sa) (a := a) v w)
        omega
      · rw [hQ v w r e2] at e1; exact Bool.noConfusion e1
    · have jv := (h.hO v p1 e1).1
      have ev := edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) v
      have ew := edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) w
      rw [h.XB1 r jv, jv, Nat.beq_refl]
      cases e2 : OL (gb sb) (ga sa) (off D sb sa) w p1
      · have := word_one (rho' (gb sb) (ga sa) (off D sb sa) v) (lam (gb sb) (ga sa) (off D sb sa) w) (lam' (gb sb) (ga sa) (off D sb sa) w) ev.1
        simp only [bi_false (p := false) rfl, bi_true (p := true) rfl, Int.zero_mul, Int.one_mul]
        omega
      · have := word_two (rho (gb sb) (ga sa) (off D sb sa) v) (rho' (gb sb) (ga sa) (off D sb sa) v) (lam (gb sb) (ga sa) (off D sb sa) w) (lam' (gb sb) (ga sa) (off D sb sa) w)
        simp only [bi_true (p := true) rfl, Int.one_mul]
        omega
  have e : (su fun v => su fun w => bi (LB D sb v w) * (4 * (bi (OL (gb sb) (ga sa) (off D sb sa) v p1) * (lam' (gb sb) (ga sa) (off D sb sa) w - lam (gb sb) (ga sa) (off D sb sa) w)
          - bi (OL (gb sb) (ga sa) (off D sb sa) w p1) * (2 * rho (gb sb) (ga sa) (off D sb sa) v + rho' (gb sb) (ga sa) (off D sb sa) v)) + bi (Nat.beq (gb sb v) (pl c 1)) * XB D sb sa a v w
          + 4 * bi (OL (gb sb) (ga sa) (off D sb sa) w p1))) =
      4 * (su fun v => su fun w => bi (LB D sb v w) * (bi (OL (gb sb) (ga sa) (off D sb sa) v p1) * (lam' (gb sb) (ga sa) (off D sb sa) w - lam (gb sb) (ga sa) (off D sb sa) w)
          - bi (OL (gb sb) (ga sa) (off D sb sa) w p1) * (2 * rho (gb sb) (ga sa) (off D sb sa) v + rho' (gb sb) (ga sa) (off D sb sa) v))) + SXB D sb sa a (pl c 1)
        + 4 * su fun q => bi (OL (gb sb) (ga sa) (off D sb sa) q p1) * lf (LB D sb) q := by
    rw [← lf_pairs]
    unfold SXB
    rw [← su_smul, ← su_smul, ← su_add, ← su_add]
    refine su_congr fun v => ?_
    rw [← su_smul, ← su_smul, ← su_add, ← su_add]
    exact su_congr fun w => by grind
  rw [e] at key
  have r1 : (2 * (a : Int) - 1) * (su fun q => bi (OL (gb sb) (ga sa) (off D sb sa) q p1) * lf (LB D sb) q) =
      (2 * a - 2) * (su fun q => bi (OL (gb sb) (ga sa) (off D sb sa) q p1) * lf (LB D sb) q) + su fun q => bi (OL (gb sb) (ga sa) (off D sb sa) q p1) * lf (LB D sb) q := by grind
  rw [r1] at g
  omega

/-- **One side in general.** The parameter `s` measures the influence of the wrong edges to neighbouring groups. -/
theorem Main.side_low (h : Main C L a b D sb sa c μ τ β) (hL : 1000 ≤ L) (hb : 100 ≤ b) {s : Int} (hs : 4 * (a : Int) ≤ s * L) {p1 : Fin m} (hp : ga sa p1 = pl c 2) (lp : lf (LA D sa) p1 = 0) :
    ct (OL (gb sb) (ga sa) (off D sb sa)) * (V0 a b β + τ * (a - 1)) + (2 * a - 1 - s) * (su fun q => bi (OL (gb sb) (ga sa) (off D sb sa) q p1) * lf (LB D sb) q) ≤
      gL D sb sa + (su fun v => su fun w => bi (LB D sb v w) * (bi (OL (gb sb) (ga sa) (off D sb sa) v p1) * lam (gb sb) (ga sa) (off D sb sa) w))
        + ct (OL (gb sb) (ga sa) (off D sb sa)) * su fun t => bi (LA D sa p1 t) * sig (gb sb) (ga sa) (off D sb sa) t := by
  have g := h.gL_eq hp lp
  have k1 : (su fun v => su fun w => bi (LB D sb v w) * (bi (OL (gb sb) (ga sa) (off D sb sa) w p1) * (2 * xr (gb sb) (ga sa) (off D sb sa) v))) ≤
      s * su fun q => bi (OL (gb sb) (ga sa) (off D sb sa) q p1) * lf (LB D sb) q := by
    rw [su_comm fun v w => bi (LB D sb v w) * (bi (OL (gb sb) (ga sa) (off D sb sa) w p1) * (2 * xr (gb sb) (ga sa) (off D sb sa) v)), ← su_smul]
    refine su_le fun q => ?_
    have e : (su fun v => bi (LB D sb v q) * (bi (OL (gb sb) (ga sa) (off D sb sa) q p1) * (2 * xr (gb sb) (ga sa) (off D sb sa) v))) =
        bi (OL (gb sb) (ga sa) (off D sb sa) q p1) * (2 * su fun v => bi (LB D sb v q) * xr (gb sb) (ga sa) (off D sb sa) v) := by
      rw [← su_smul, ← su_smul]; exact su_congr fun v => by grind
    rw [e, Int.mul_left_comm s]
    exact Int.mul_le_mul_of_nonneg_left (before_small (by omega) (lf_nonneg q) (h.few.near.xr_before hL hb q).2 hs) (bi_nonneg _)
  have k2 : 0 ≤ su fun v => su fun w => bi (LB D sb v w) * (bi (OL (gb sb) (ga sa) (off D sb sa) v p1) * (lam' (gb sb) (ga sa) (off D sb sa) w - lam (gb sb) (ga sa) (off D sb sa) w)
          - bi (OL (gb sb) (ga sa) (off D sb sa) w p1) * (2 * rho (gb sb) (ga sa) (off D sb sa) v + rho' (gb sb) (ga sa) (off D sb sa) v)
          + (bi (OL (gb sb) (ga sa) (off D sb sa) w p1) * (2 * xr (gb sb) (ga sa) (off D sb sa) v) + bi (OL (gb sb) (ga sa) (off D sb sa) v p1) * lam (gb sb) (ga sa) (off D sb sa) w)) := by
    refine su_nonneg fun v => su_nonneg fun w => bi_mul_nonneg fun r => ?_
    have ev := edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) v
    have ew := edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) w
    rw [xr_eq (off_lt D sb sa) v]
    have q1 := Int.mul_nonneg (bi_nonneg (OL (gb sb) (ga sa) (off D sb sa) v p1)) ew.2.2.2
    have q2 := Int.mul_nonneg (bi_nonneg (OL (gb sb) (ga sa) (off D sb sa) w p1)) ev.2.1
    grind
  have e : (su fun v => su fun w => bi (LB D sb v w) * (bi (OL (gb sb) (ga sa) (off D sb sa) v p1) * (lam' (gb sb) (ga sa) (off D sb sa) w - lam (gb sb) (ga sa) (off D sb sa) w)
          - bi (OL (gb sb) (ga sa) (off D sb sa) w p1) * (2 * rho (gb sb) (ga sa) (off D sb sa) v + rho' (gb sb) (ga sa) (off D sb sa) v)
          + (bi (OL (gb sb) (ga sa) (off D sb sa) w p1) * (2 * xr (gb sb) (ga sa) (off D sb sa) v) + bi (OL (gb sb) (ga sa) (off D sb sa) v p1) * lam (gb sb) (ga sa) (off D sb sa) w))) =
      (su fun v => su fun w => bi (LB D sb v w) * (bi (OL (gb sb) (ga sa) (off D sb sa) v p1) * (lam' (gb sb) (ga sa) (off D sb sa) w - lam (gb sb) (ga sa) (off D sb sa) w)
          - bi (OL (gb sb) (ga sa) (off D sb sa) w p1) * (2 * rho (gb sb) (ga sa) (off D sb sa) v + rho' (gb sb) (ga sa) (off D sb sa) v)))
        + ((su fun v => su fun w => bi (LB D sb v w) * (bi (OL (gb sb) (ga sa) (off D sb sa) w p1) * (2 * xr (gb sb) (ga sa) (off D sb sa) v)))
          + su fun v => su fun w => bi (LB D sb v w) * (bi (OL (gb sb) (ga sa) (off D sb sa) v p1) * lam (gb sb) (ga sa) (off D sb sa) w)) := by
    rw [← su_add, ← su_add]
    refine su_congr fun v => ?_
    rw [← su_add, ← su_add]
    exact su_congr fun w => by grind
  rw [e] at k2
  have r1 : (2 * (a : Int) - 1) * (su fun q => bi (OL (gb sb) (ga sa) (off D sb sa) q p1) * lf (LB D sb) q) =
      (2 * a - 1 - s) * (su fun q => bi (OL (gb sb) (ga sa) (off D sb sa) q p1) * lf (LB D sb) q) + s * su fun q => bi (OL (gb sb) (ga sa) (off D sb sa) q p1) * lf (LB D sb) q := by grind
  rw [r1] at g
  omega
end
end BookCrossing.Stable
