import BookCrossing.Square.Dirty
/-!
# What the vertices of `A_{c+2}` with a wrong edge to `B_c` cost

Almost all vertices of `B_c` have a wrong edge to the last vertex of `A_{c+2}` and no other wrong edge to `A_{c+2}`. Therefore every other vertex of `A_{c+2}` with a wrong edge to `B_c` is in conflict with it, or it is responsible for an additional cost of the words of `B_c`.
`Cor3.dirty_pay`: each of these vertices costs at least `P`, where `P` is at most `0.6 b`, and it costs `2 b + P` if it is not among the last `a / q` vertices of `A_{c+2}`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

/-- `10 ^ 24` -/
local notation "𝓔" => (1000000000000000000000000 : Int)

/-- the last vertex of a part of a group -/
theorem Ord.last_in {n : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool} (h : Ord J R) {S : Fin n → Bool} {c : Nat} (hS : ∀ v, S v = true → J v = c) {v : Fin n} (hv : S v = true) :
    ∃ u, S u = true ∧ ∀ w, S w = true → w = u ∨ R w u = true := by
  have key : ∀ (k : Nat) (v : Fin n), rg R v ≤ k → S v = true → ∃ u, S u = true ∧ ∀ w, S w = true → w = u ∨ R w u = true := by
    intro k
    induction k with
    | zero =>
      refine fun v hk hv => ⟨v, hv, fun w hw => ?_⟩
      rcases h.tot w v ((hS w hw).trans (hS v hv).symm) with e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · have := ex_su (P := fun u => R v u) e
        unfold rg at hk; omega
    | succ k ih =>
      intro v hk hv
      by_cases g : ∃ w, S w = true ∧ R v w = true
      · obtain ⟨w, h1, h2⟩ := g
        exact ih w (by have := h.rev.lf_lt h2; have e1 : lf (fun v w => R w v) w = rg R w := rfl; have e2 : lf (fun v w => R w v) v = rg R v := rfl; omega) h1
      · refine ⟨v, hv, fun w hw => ?_⟩
        rcases h.tot w v ((hS w hw).trans (hS v hv).symm) with e | e | e
        · exact Or.inl e
        · exact Or.inr e
        · exact absurd ⟨w, hw, e⟩ g
  exact key (rg R v).toNat v (by have := rg_nonneg (R := R) v; omega) hv
/-- the number of the first vertices of a group -/
theorem Ord.few_first {n : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool} (h : Ord J R) {S : Fin n → Bool} {c : Nat} (hS : ∀ v, S v = true → J v = c) {k K : Int} (hk : 0 ≤ k) (hK : 0 ≤ K) (hv : ∀ v, S v = true → k * lf R v ≤ K) :
    k * (su fun v => bi (S v)) ≤ K + k := by
  by_cases g : ∃ v, S v = true
  · obtain ⟨v, g⟩ := g
    obtain ⟨u, u1, u2⟩ := h.last_in hS g
    have k1 : (su fun v => bi (S v)) ≤ (su fun w => bi (R w u)) + su fun w => bi (decide (u = w)) := by
      rw [← su_add]
      refine su_le fun w => ?_
      cases e : S w
      · exact Int.add_nonneg (bi_nonneg _) (bi_nonneg _)
      · rcases u2 w e with f | f
        · rw [f, decide_eq_true rfl]; have := bi_nonneg (R u u); rw [bi_true (p := true) rfl]; omega
        · rw [f]; have := bi_nonneg (decide (u = w)); rw [bi_true (p := true) rfl]; omega
    rw [su_eq1] at k1
    have k2 := Int.mul_le_mul_of_nonneg_left k1 hk
    have k3 := hv u u1
    rw [Int.mul_add, Int.mul_one] at k2
    unfold lf at k3; omega
  · rw [su_zero fun v => bi_false (Bool.eq_false_iff.2 fun e => g ⟨v, e⟩), Int.mul_zero]; omega
/-- a part of a group whose pairs cost little is small -/
theorem few_pairs2 {u b P T : Int} (hb : 1000 ≤ b) (e : u * u = u + 2 * P) (h1 : 4 * P ≤ T) (h2 : 100000 * T ≤ b * b) : 100 * u ≤ b := by
  rcases (by omega : 100 * u ≤ b ∨ b + 1 ≤ 100 * u) with g | g
  · exact g
  · exfalso
    have p := Int.mul_le_mul g (by omega : b - 99 ≤ 100 * u - 100) (by omega) (by omega)
    have q := Int.mul_le_mul_of_nonneg_right hb (by omega : 0 ≤ b)
    grind

section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int} {p s : Fin m}
/-- the wrong edge between `A_{c+2}` and `B_c` in the pairs `v, w` and `r, t` has another page than the two edges at its ends -/
def KS (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (c : Nat) (v w : Fin m) (r t : Fin n) : Bool := SK (ga sa) (gb sb) (LA D sa) (LB D sb) (fun s v => off D sb sa v s) (pl c 2) c v w r t
/-- the additional crossings of this kind whose first vertex is `v` -/
def SKr (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (c : Nat) (v : Fin m) : Int := su fun w => su fun r => su fun t => bi (KS D sb sa c v w r t)
theorem SKr_nonneg (v : Fin m) : 0 ≤ SKr D sb sa c v := su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
/-- all of them -/
theorem Cor3.skr_sum (h : Cor3 R L a b D sb sa c μ τ β p s) : (su fun v => SKr D sb sa c v) ≤ SQL D sb sa (pl c 2) := by
  have oa := ord_a (D := D) h.near.ra
  have pp := pl_12 h.hc
  unfold SKr SQL
  rw [q4_out fun v w s t => bi (Nat.beq (ga sa s) (pl c 2)) * (bi (SL D sb sa v w s t) + bi (SL2 D sb sa v w s t))]
  refine su_le fun s => su_le fun t => su_le fun v => su_le fun w => ?_
  cases r : KS D sb sa c s t v w
  · exact Int.mul_nonneg (bi_nonneg _) (Int.add_nonneg (bi_nonneg _) (bi_nonneg _))
  · unfold KS SK at r
    have r := Bool.and_eq_true_iff.1 r
    have r1 := Bool.and_eq_true_iff.1 r.1
    have r2 := Bool.and_eq_true_iff.1 r.2
    have r3 := Bool.and_eq_true_iff.1 r2.1
    have e1 := beq_iff.1 r1.1
    have e2 := beq_iff.1 r1.2
    have e3 := oa.grp s t r3.1
    have q : SL D sb sa v w s t = true := by
      unfold SL nL
      rw [nov_false h.hI, r3.1, r3.2, r2.2, ← e3, e2, e1, pp.2.2.1, Nat.beq_refl]; rfl
    have := bi_nonneg (SL2 D sb sa v w s t)
    rw [e1, Nat.beq_refl, q, bi_true (p := true) rfl]; omega
/-- **A wrong edge `v x`**, if a later vertex `z` has an edge of another page to `x` -/
theorem Cor3.skr_a (h : Cor3 R L a b D sb sa c μ τ β p s) {v z : Fin m} {x : Fin n} (iv : ga sa v = pl c 2) (jx : gb sb x = c) (r : LA D sa v z = true) (f1 : off D sb sa x v ≠ 0) (f2 : off D sb sa x v ≠ off D sb sa x z) :
    lf (LB D sb) x ≤ (su fun t => bi (KS D sb sa c v z t x)) + yr (gb sb) (ga sa) (off D sb sa) v := by
  have ob := ord_b (D := D) h.near.rb
  have pp := pl_12 h.hc
  unfold lf yr
  rw [← su_add]
  refine su_le fun t => ?_
  have n1 := bi_nonneg (KS D sb sa c v z t x)
  have n2 := bi_nonneg (Nat.beq (gb sb t) (pl (ga sa v) 1) && !Nat.beq (off D sb sa t v) 0)
  cases e : LB D sb t x
  · rw [bi_false (p := false) rfl]; omega
  · have jt := (ob.grp t x e).trans jx
    by_cases g : off D sb sa t v = 0
    · have k : KS D sb sa c v z t x = true := SK_true iv jt r e (by rw [g]; exact f1) f2
      rw [k]; show 1 ≤ 1 + _; omega
    · rw [iv, pp.2.2.1, jt, Nat.beq_refl, beq_ne g]; show 1 ≤ _ + 1; omega
theorem skr_col (v z : Fin m) (x : Fin n) : (su fun t => bi (KS D sb sa c v z t x)) ≤ SKr D sb sa c v := by
  unfold SKr
  refine Int.le_trans ?_ (su_ge (F := fun w => su fun r => su fun t => bi (KS D sb sa c v w r t)) (fun _ => su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _) z)
  exact su_le fun t => su_ge (F := fun t' => bi (KS D sb sa c v z t t')) (fun _ => bi_nonneg _) x
/-- **A wrong edge `v x`**, if a later vertex `z` has wrong edges to the vertices in `T`, and these come after `x` -/
theorem Cor3.skr_b (h : Cor3 R L a b D sb sa c μ τ β p s) {v z : Fin m} {x : Fin n} (iv : ga sa v = pl c 2) (jx : gb sb x = c) (r : LA D sa v z = true) (f1 : off D sb sa x v ≠ 0) (T : Fin n → Bool)
    (hT : ∀ w, T w = true → LB D sb x w = true ∧ off D sb sa w z ≠ 0) : (su fun w => bi (T w)) ≤ SKr D sb sa c v + yr (gb sb) (ga sa) (off D sb sa) v := by
  have ob := ord_b (D := D) h.near.rb
  have pp := pl_12 h.hc
  have k : (su fun w => bi (T w)) ≤ (su fun w => bi (KS D sb sa c v z x w)) + yr (gb sb) (ga sa) (off D sb sa) v := by
    unfold yr
    rw [← su_add]
    refine su_le fun t => ?_
    have n1 := bi_nonneg (KS D sb sa c v z x t)
    have n2 := bi_nonneg (Nat.beq (gb sb t) (pl (ga sa v) 1) && !Nat.beq (off D sb sa t v) 0)
    cases e : T t
    · rw [bi_false (p := false) rfl]; omega
    · obtain ⟨h1, h2⟩ := hT t e
      by_cases g : off D sb sa t v = 0
      · have k : KS D sb sa c v z x t = true := SK_true iv jx r h1 (by rw [g]; exact f1.symm) (by rw [g]; exact h2.symm)
        rw [k]; show 1 ≤ 1 + _; omega
      · rw [iv, pp.2.2.1, (ob.grp x t h1).symm.trans jx, Nat.beq_refl, beq_ne g]; show 1 ≤ _ + 1; omega
  refine Int.le_trans k (Int.add_le_add_right ?_ _)
  unfold SKr
  refine Int.le_trans ?_ (su_ge (F := fun w => su fun r => su fun t => bi (KS D sb sa c v w r t)) (fun _ => su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _) z)
  exact su_ge (F := fun r => su fun t => bi (KS D sb sa c v z r t)) (fun _ => su_nonneg fun _ => bi_nonneg _) x

/-- the vertices of `B_c` that are not among the first ones and have a wrong edge to a vertex before `z`, but not to `z` -/
def XZ (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (b c : Nat) (z : Fin m) (x : Fin n) : Bool :=
  Nat.beq (gb sb x) c && (decide ((b : Int) ≤ 8 * lf (LB D sb) x) && (Nat.beq (off D sb sa x z) 0 && decide (1 ≤ su fun v => bi (LA D sa v z && !Nat.beq (off D sb sa x v) 0))))
theorem Cor3.xz_few (h : Cor3 R L a b D sb sa c μ τ β p s) {z : Fin m} (iz : ga sa z = pl c 2) : b * (su fun x => bi (XZ D sb sa b c z x)) ≤ 9 * SQL D sb sa (pl c 2) := by
  have oa := ord_a (D := D) h.near.ra
  have bz := h.drw.reg.sizes
  have key : ∀ x, b * bi (XZ D sb sa b c z x) ≤ 9 * su fun v => su fun w => su fun t => bi (KS D sb sa c v w t x) := fun x => by
    cases e : XZ D sb sa b c z x
    · rw [bi_false (p := false) rfl, Int.mul_zero]
      exact Int.mul_nonneg (by decide) (su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _)
    · unfold XZ at e
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff] at e
      obtain ⟨e1, e2, e3, e4⟩ := e
      obtain ⟨v, hv⟩ := su_exists e4
      have hv := Bool.and_eq_true_iff.1 hv
      have f1 := not_beq_iff.1 hv.2
      have iv := (oa.grp v z hv.1).trans iz
      have k1 := h.skr_a iv e1 hv.1 f1 (by rw [e3]; exact f1)
      have k2 := h.few_right iv (ex_su (P := fun u => LA D sa v u) hv.1)
      have k3 : (su fun t => bi (KS D sb sa c v z t x)) ≤ su fun v => su fun w => su fun t => bi (KS D sb sa c v w t x) := by
        refine Int.le_trans ?_ (su_ge (F := fun v => su fun w => su fun t => bi (KS D sb sa c v w t x)) (fun _ => su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _) v)
        exact su_ge (F := fun w => su fun t => bi (KS D sb sa c v w t x)) (fun _ => su_nonneg fun _ => bi_nonneg _) z
      rw [bi_true (p := true) rfl, Int.mul_one]
      omega
  have k := su_le key
  rw [su_smul, su_smul] at k
  have cm : (su fun x => su fun v => su fun w => su fun t => bi (KS D sb sa c v w t x)) = su fun v => SKr D sb sa c v := by
    rw [su_comm fun x v => su fun w => su fun t => bi (KS D sb sa c v w t x)]
    refine su_congr fun v => ?_
    unfold SKr
    rw [su_comm fun x w => su fun t => bi (KS D sb sa c v w t x)]
    exact su_congr fun w => su_comm fun x t => bi (KS D sb sa c v w t x)
  rw [cm] at k
  have := h.skr_sum
  omega

/-- few vertices of `B_c` have no wrong edge to `A_{c+2}` -/
theorem Cor3.xl_free (h : Cor3 R L a b D sb sa c μ τ β p s) : 100 * (su fun w => bi (Nat.beq (gb sb w) c && decide (xl (gb sb) (ga sa) (off D sb sa) w = 0))) ≤ b := by
  have hN := h.near
  have ob := ord_b (D := D) hN.rb
  have z := h.drw.reg.sizes
  have r2 := h.drw.reg.few
  have T := h.drw.surplus_le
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
  have s1 := sxb_le (b := b) hN h.hc
  have z2 := Int.mul_le_mul_of_nonneg_left (by omega : 𝓔 * R ≤ b) (by omega : 0 ≤ (b : Int))
  have z4 := mul_self_nonneg (b : Int)
  rw [Int.mul_left_comm] at z2
  exact few_pairs2 (by omega) k u (by omega : 100000 * SXB D sb sa a c ≤ b * b)
/-- the part `SQL` is small -/
theorem Cor3.sql_small (h : Cor3 R L a b D sb sa c μ τ β p s) : 4 * SQL D sb sa (pl c 2) ≤ 9 * (b * R) := by
  refine Int.le_trans ?_ h.drw.surplus_le
  have e := h.near.surplus_eq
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
  have := pl_lt c 2
  rcases (by omega : pl c 2 = 0 ∨ pl c 2 = 1 ∨ pl c 2 = 2) with f | f | f <;> rw [f] <;> omega
theorem Cor3.xz_num (h : Cor3 R L a b D sb sa c μ τ β p s) {z : Fin m} (iz : ga sa z = pl c 2) : 1000000 * (su fun x => bi (XZ D sb sa b c z x)) ≤ b := by
  have k1 := h.xz_few iz
  have k2 := h.sql_small
  have z := h.drw.reg.sizes
  have r2 := h.drw.reg.few
  refine Int.le_of_mul_le_mul_left (a := (b : Int)) ?_ (by omega)
  have z2 := Int.mul_le_mul_of_nonneg_left (by omega : 𝓔 * R ≤ b) (by omega : 0 ≤ (b : Int))
  have z4 := mul_self_nonneg (b : Int)
  rw [Int.mul_left_comm] at z2 ⊢
  omega

/-- the vertices of `B_c` that are not among the first ones and have a wrong edge to `z` -/
def TZ (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (b c : Nat) (z : Fin m) (w : Fin n) : Bool :=
  Nat.beq (gb sb w) c && (decide ((b : Int) ≤ 4 * lf (LB D sb) w) && !Nat.beq (off D sb sa w z) 0)
/-- **Most vertices of `B_c` have a wrong edge to the last vertex `z` of `A_{c+2}`.** -/
theorem Cor3.tz_many (h : Cor3 R L a b D sb sa c μ τ β p s) {z : Fin m} (iz : ga sa z = pl c 2) (lz : rg (LA D sa) z = 0) : 73 * (b : Int) ≤ 100 * su fun w => bi (TZ D sb sa b c z w) := by
  have ob := ord_b (D := D) h.near.rb
  have oa := ord_a (D := D) h.near.ra
  have pp := pl_12 h.hc
  have bz := h.drw.reg.sizes
  obtain ⟨H, H0, H1, _, _, H2⟩ := h.drw.dev_b
  have u := (H2 _ h.hc).1
  rw [h.u0] at u
  have g1 := h.xl_free
  have g2 := h.xz_num iz
  have g3 : 4 * (su fun v => bi (Nat.beq (gb sb v) c && decide (4 * lf (LB D sb) v < (b : Int)))) ≤ (b : Int) + 4 := ob.few_first (fun v r => beq_iff.1 (Bool.and_eq_true_iff.1 r).1) (by decide) (by omega) fun v r => by
    have := of_decide_eq_true (Bool.and_eq_true_iff.1 r).2; omega
  have sz := h.sizes.2.2.2.1
  have k : gs (gb sb) c ≤ (su fun w => bi (TZ D sb sa b c z w)) + (su fun w => bi (Nat.beq (gb sb w) c && decide (xl (gb sb) (ga sa) (off D sb sa) w = 0))) + (su fun x => bi (XZ D sb sa b c z x))
      + su fun v => bi (Nat.beq (gb sb v) c && decide (4 * lf (LB D sb) v < (b : Int))) := by
    unfold gs
    rw [← su_add, ← su_add, ← su_add]
    refine su_le fun w => ?_
    have n1 := bi_nonneg (TZ D sb sa b c z w)
    have n2 := bi_nonneg (Nat.beq (gb sb w) c && decide (xl (gb sb) (ga sa) (off D sb sa) w = 0))
    have n3 := bi_nonneg (XZ D sb sa b c z w)
    have n4 := bi_nonneg (Nat.beq (gb sb w) c && decide (4 * lf (LB D sb) w < (b : Int)))
    cases jw : Nat.beq (gb sb w) c
    · rw [jw] at n2 n4; rw [bi_false (p := false) rfl]; omega
    · rw [jw] at n2 n4
      by_cases e1 : 4 * lf (LB D sb) w < (b : Int)
      · rw [decide_eq_true e1, show bi (true && true) = 1 from rfl, bi_true (p := true) rfl]; omega
      · by_cases e2 : xl (gb sb) (ga sa) (off D sb sa) w = 0
        · rw [decide_eq_true e2, show bi (true && true) = 1 from rfl, bi_true (p := true) rfl]; omega
        · by_cases e3 : off D sb sa w z = 0
          · -- there is a wrong edge to another vertex
            have x0 : 0 ≤ xl (gb sb) (ga sa) (off D sb sa) w := su_nonneg fun _ => bi_nonneg _
            obtain ⟨v, hv⟩ := su_exists (P := fun t => Nat.beq (ga sa t) (pl (gb sb w) 2) && !Nat.beq (off D sb sa w t) 0) (by unfold xl at x0 e2; omega)
            have hv := Bool.and_eq_true_iff.1 hv
            have iv := beq_iff.1 hv.1
            rw [beq_iff.1 jw] at iv
            have f1 := not_beq_iff.1 hv.2
            have r : LA D sa v z = true := by
              rcases oa.tot v z (iv.trans iz.symm) with e | e | e
              · subst e; exact absurd e3 f1
              · exact e
              · have := ex_su (P := fun y => LA D sa z y) e
                unfold rg at lz; omega
            have e4 : XZ D sb sa b c z w = true := by
              unfold XZ
              rw [jw, e3, decide_eq_true (by omega : (b : Int) ≤ 8 * lf (LB D sb) w), decide_eq_true (ex_su (P := fun v => LA D sa v z && !Nat.beq (off D sb sa w v) 0) (w := v) (by rw [r, hv.2]; rfl))]
              rfl
            rw [e4] at n3 ⊢; rw [bi_true (p := true) rfl]; omega
          · have e4 : TZ D sb sa b c z w = true := by
              unfold TZ
              rw [jw, beq_ne e3, decide_eq_true (by omega : (b : Int) ≤ 4 * lf (LB D sb) w)]; rfl
            rw [e4, bi_true (p := true) rfl]; omega
  omega

/-- the vertices of `B_c` that are not among the first ones and have at least two wrong edges with `f = 1` to `A_{c+2}` -/
theorem Cor3.col_two (h : Cor3 R L a b D sb sa c μ τ β p s) : 90 * (su fun x => bi (Nat.beq (gb sb x) c && (decide ((b : Int) ≤ 8 * lf (LB D sb) x) && decide (2 ≤ lam' (gb sb) (ga sa) (off D sb sa) x)))) ≤ b := by
  have oa := ord_a (D := D) h.near.ra
  have pp := pl_12 h.hc
  have bz := h.drw.reg.sizes
  -- the last two vertices
  obtain ⟨z, z1, z2⟩ := oa.rev.exists_first p
  have z1 : ga sa z = pl c 2 := z1.trans h.hp
  have z2 : rg (LA D sa) z = 0 := z2
  have sz := oa.size z
  rw [z1, h.sizes.2.2.1, z2] at sz
  obtain ⟨u, u1, u2⟩ := oa.rev.second (p := z) (by show 1 ≤ lf (LA D sa) z; omega)
  have u1 : LA D sa u z = true := u1
  have u2 : ∀ t, LA D sa t z = true → t = u ∨ LA D sa t u = true := u2
  have iu : ga sa u = pl c 2 := (oa.grp u z u1).trans z1
  have k1 := h.xz_num iu
  have k2 := h.few_right iu (ex_su (P := fun t => LA D sa u t) u1)
  have k : (su fun x => bi (Nat.beq (gb sb x) c && (decide ((b : Int) ≤ 8 * lf (LB D sb) x) && decide (2 ≤ lam' (gb sb) (ga sa) (off D sb sa) x)))) ≤ (su fun x => bi (XZ D sb sa b c u x)) + yr (gb sb) (ga sa) (off D sb sa) u := by
    unfold yr
    rw [← su_add]
    refine su_le fun x => ?_
    have n1 := bi_nonneg (XZ D sb sa b c u x)
    have n2 := bi_nonneg (Nat.beq (gb sb x) (pl (ga sa u) 1) && !Nat.beq (off D sb sa x u) 0)
    cases e : (Nat.beq (gb sb x) c && (decide ((b : Int) ≤ 8 * lf (LB D sb) x) && decide (2 ≤ lam' (gb sb) (ga sa) (off D sb sa) x)))
    · rw [bi_false (p := false) rfl]; omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff] at e
      obtain ⟨e1, e2, e3⟩ := e
      by_cases g : off D sb sa x u = 0
      · -- there is a wrong edge before `u`
        have ex : 1 ≤ su fun v => bi (LA D sa v u && !Nat.beq (off D sb sa x v) 0) := by
          have k3 : lam' (gb sb) (ga sa) (off D sb sa) x ≤ (su fun v => bi (LA D sa v u && !Nat.beq (off D sb sa x v) 0)) + su fun v => bi (decide (z = v)) := by
            unfold lam'
            rw [← su_add]
            refine su_le fun v => ?_
            have n3 := bi_nonneg (LA D sa v u && !Nat.beq (off D sb sa x v) 0)
            have n4 := bi_nonneg (decide (z = v))
            cases f : (Nat.beq (ga sa v) (pl (gb sb x) 2) && Nat.beq (off D sb sa x v) 1)
            · rw [bi_false (p := false) rfl]; omega
            · have f := Bool.and_eq_true_iff.1 f
              have iv := beq_iff.1 f.1
              rw [e1] at iv
              have f1 := beq_iff.1 f.2
              rcases oa.tot v z (iv.trans z1.symm) with q | q | q
              · rw [decide_eq_true q.symm, bi_true (p := true) rfl]; omega
              · rcases u2 v q with q' | q'
                · rw [q', g] at f1; exact absurd f1 (by decide)
                · rw [q', f1, show bi (true && !Nat.beq 1 0) = 1 from rfl, bi_true (p := true) rfl]; omega
              · have := ex_su (P := fun y => LA D sa z y) q
                unfold rg at z2; omega
          rw [su_eq1] at k3
          omega
        have e4 : XZ D sb sa b c u x = true := by
          unfold XZ
          rw [e1, g, decide_eq_true e2, decide_eq_true ex, Nat.beq_refl]; rfl
        rw [e4, bi_true (p := true) rfl]; omega
      · rw [iu, pp.2.2.1, e1, beq_ne g, Nat.beq_refl]; show 1 ≤ _ + 1; omega
  omega
/-- the words of the vertices of `B_c` -/
theorem Cor3.XB0 (h : Cor3 R L a b D sb sa c μ τ β p s) {v w : Fin n} (r : LB D sb v w = true) (jv : gb sb v = c) : XB D sb sa a v w =
    wt3 (-2 - (rho (gb sb) (ga sa) (off D sb sa) v + rho' (gb sb) (ga sa) (off D sb sa) v) + lam' (gb sb) (ga sa) (off D sb sa) w) (0 + rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w)
      (0 - (lam' (gb sb) (ga sa) (off D sb sa) w + lam (gb sb) (ga sa) (off D sb sa) w) + rho' (gb sb) (ga sa) (off D sb sa) v) := by
  rw [h.near.XB_eq r, jv, h.t0, h.t1, h.t2]
/-- **Few vertices of `B_c` have a wrong edge to `A_c`**, except for the last ones. -/
theorem Cor3.few_xr (h : Cor3 R L a b D sb sa c μ τ β p s) : 1000000 * (su fun w => bi (Nat.beq (gb sb w) c && (decide ((b : Int) ≤ 40 * rg (LB D sb) w) && !decide (xr (gb sb) (ga sa) (off D sb sa) w = 0)))) ≤ b := by
  have ob := ord_b (D := D) h.near.rb
  have bz := h.drw.reg.sizes
  have r2 := h.drw.reg.few
  obtain ⟨H, H0, H1, _, _, H2⟩ := h.drw.dev_b
  have u := (H2 _ h.hc).1
  rw [h.u0] at u
  have sz := h.sizes.2.2.2.1
  have g2 := h.col_two
  have g3 := few_ends ob c (B := b) (by omega)
  have key : ∀ w, b * bi (Nat.beq (gb sb w) c && (decide ((b : Int) ≤ 40 * rg (LB D sb) w) && !decide (xr (gb sb) (ga sa) (off D sb sa) w = 0))) ≤ 18 * su fun x => bi (LB D sb w x) * (bi (Nat.beq (gb sb w) c) * XB D sb sa a w x) := fun w => by
    have n0 : ∀ x, 0 ≤ bi (LB D sb w x) * (bi (Nat.beq (gb sb w) c) * XB D sb sa a w x) := fun x => Int.mul_nonneg (bi_nonneg _) (Int.mul_nonneg (bi_nonneg _) (XB_nonneg _ _))
    cases e : (Nat.beq (gb sb w) c && (decide ((b : Int) ≤ 40 * rg (LB D sb) w) && !decide (xr (gb sb) (ga sa) (off D sb sa) w = 0)))
    · rw [bi_false (p := false) rfl, Int.mul_zero]
      exact Int.mul_nonneg (by decide) (su_nonneg n0)
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff] at e
      obtain ⟨e1, e2, e3⟩ := e
      -- the vertices after `w` that are not among the first ones
      have k1 : (b : Int) ≤ 40 * su fun x => bi (LB D sb w x && decide ((b : Int) ≤ 8 * lf (LB D sb) x)) := by
        by_cases g : (b : Int) ≤ 8 * lf (LB D sb) w
        · have k2 : rg (LB D sb) w ≤ su fun x => bi (LB D sb w x && decide ((b : Int) ≤ 8 * lf (LB D sb) x)) := su_le fun x => bi_le fun r => by
            have := ob.lf_lt r
            rw [r, decide_eq_true (by omega : (b : Int) ≤ 8 * lf (LB D sb) x)]; rfl
          omega
        · have s1 := ob.size w
          rw [e1, sz] at s1
          have k2 : rg (LB D sb) w ≤ (su fun x => bi (LB D sb w x && decide ((b : Int) ≤ 8 * lf (LB D sb) x))) + su fun v => bi (Nat.beq (gb sb v) c && decide (8 * lf (LB D sb) v < (b : Int))) := by
            unfold rg
            rw [← su_add]
            refine su_le fun x => ?_
            have n1 := bi_nonneg (LB D sb w x && decide ((b : Int) ≤ 8 * lf (LB D sb) x))
            have n2 := bi_nonneg (Nat.beq (gb sb x) c && decide (8 * lf (LB D sb) x < (b : Int)))
            cases r : LB D sb w x
            · rw [r] at n1; rw [bi_false (p := false) rfl]; omega
            · rw [r] at n1
              by_cases g1 : (b : Int) ≤ 8 * lf (LB D sb) x
              · rw [decide_eq_true g1, show bi (true && true) = 1 from rfl, bi_true (p := true) rfl]; omega
              · rw [(ob.grp w x r).symm.trans e1, Nat.beq_refl, decide_eq_true (by omega : 8 * lf (LB D sb) x < (b : Int)), show bi (true && true) = 1 from rfl, bi_true (p := true) rfl]; omega
          omega
      -- the words
      have k2 : 4 * (su fun x => bi (LB D sb w x && decide ((b : Int) ≤ 8 * lf (LB D sb) x))) ≤ (su fun x => bi (LB D sb w x) * (bi (Nat.beq (gb sb w) c) * XB D sb sa a w x))
          + 4 * su fun x => bi (Nat.beq (gb sb x) c && (decide ((b : Int) ≤ 8 * lf (LB D sb) x) && decide (2 ≤ lam' (gb sb) (ga sa) (off D sb sa) x))) := by
        rw [← su_smul, ← su_smul, ← su_add]
        refine su_le fun x => ?_
        have n1 := n0 x
        have n2 := bi_nonneg (Nat.beq (gb sb x) c && (decide ((b : Int) ≤ 8 * lf (LB D sb) x) && decide (2 ≤ lam' (gb sb) (ga sa) (off D sb sa) x)))
        cases r : (LB D sb w x && decide ((b : Int) ≤ 8 * lf (LB D sb) x))
        · rw [bi_false (p := false) rfl]; omega
        · have r := Bool.and_eq_true_iff.1 r
          have r2 := of_decide_eq_true r.2
          rw [bi_true (p := true) rfl]
          by_cases g : 2 ≤ lam' (gb sb) (ga sa) (off D sb sa) x
          · rw [(ob.grp w x r.1).symm.trans e1, r.2, decide_eq_true g, Nat.beq_refl, show bi (true && (true && true)) = 1 from rfl]; omega
          · have ew := edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) w
            have xw := xr_eq (off_lt D sb sa) (J := gb sb) (I := ga sa) w
            have q : 4 ≤ XB D sb sa a w x := by
              rw [h.XB0 r.1 e1]
              refine Int.not_lt.1 fun f => ?_
              have := (wt3_zero f).1
              omega
            rw [r.1, e1, Nat.beq_refl, bi_true (p := true) rfl, Int.one_mul, Int.one_mul]; omega
      rw [bi_true (p := true) rfl, Int.mul_one]
      omega
  have k := su_le key
  rw [su_smul, su_smul] at k
  have k : b * _ ≤ 18 * SXB D sb sa a c := k
  have s1 := sxb_le (b := b) h.near h.hc
  have T := h.drw.surplus_le
  refine Int.le_of_mul_le_mul_left (a := (b : Int)) ?_ (by omega)
  have z2 := Int.mul_le_mul_of_nonneg_left (by omega : 𝓔 * R ≤ b) (by omega : 0 ≤ (b : Int))
  have z4 := mul_self_nonneg (b : Int)
  rw [Int.mul_left_comm] at z2 ⊢
  omega

/-- the vertices of `A_{c+2}` with a wrong edge to `B_c`, except for the last vertex -/
def DN (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (c : Nat) : Int := su fun v => bi (Nat.beq (ga sa v) (pl c 2) && (!cln D sb sa v && decide (1 ≤ rg (LA D sa) v)))
theorem DN_nonneg : 0 ≤ DN D sb sa c := su_nonneg fun _ => bi_nonneg _
/-- what is left of the words of `B_c` -/
theorem mir_XT (h : Close L a b D sb sa) (hc : c < 3) : XT (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) a (2 - c) s =
    su fun x => su fun w => bi (LB D sb w x) * (bi (Nat.beq (gb sb x) c && (!OR (gb sb) (ga sa) (off D sb sa) w s && decide (xr (gb sb) (ga sa) (off D sb sa) w = 0))) * XB D sb sa a w x) := by
  unfold XT
  refine su_congr fun v => su_congr fun w => ?_
  rw [mir_LB h, mir_OL h, (mir_b h w).2.2.2.2.2]
  refine bi_mul_congr fun r => ?_
  rw [mir_XB h r]
  have e : Nat.beq (gb (fun v => 6 - sb v) v) (pl (2 - c) 1) = Nat.beq (gb sb v) c := bool_congr (by
    rw [mir_gb h]
    have := gb_lt sb v
    have e2 : pl (2 - c) 1 = (2 - c + 1) % 3 := rfl
    rw [beq_iff, beq_iff]; omega)
  rw [e]
/-- many vertices of `B_c` before `x` have normal edges to `A_c` and to `s` -/
theorem Cor3.good_many (h : Cor3 R L a b D sb sa c μ τ β p s) {x : Fin n} (jx : gb sb x = c) (gx : (b : Int) ≤ 4 * lf (LB D sb) x) :
    (b : Int) ≤ 6 * su fun w => bi (LB D sb w x && (!OR (gb sb) (ga sa) (off D sb sa) w s && decide (xr (gb sb) (ga sa) (off D sb sa) w = 0))) := by
  have ob := ord_b (D := D) h.near.rb
  have bz := h.drw.reg.sizes
  have r2 := h.drw.reg.few
  have hR := h.drw.reg.hR
  have k1 := h.few_xr
  have k2 : 20 * (su fun v => bi (Nat.beq (gb sb v) c && !decide ((b : Int) ≤ 40 * rg (LB D sb) v))) ≤ (b : Int) + 20 := ob.rev.few _ c (fun v r => beq_iff.1 (Bool.and_eq_true_iff.1 r).1) (by decide) (by omega) fun v r => by
    have r := (Bool.and_eq_true_iff.1 r).2
    rw [Bool.not_eq_true', decide_eq_false_iff_not] at r
    show 20 * (2 * rg (LB D sb) v + 1) ≤ _
    omega
  have k3 : (su fun w => bi (OR (gb sb) (ga sa) (off D sb sa) w s)) ≤ R := by
    have e : (su fun w => bi (OR (gb sb) (ga sa) (off D sb sa) w s)) = ct (OS (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s) := by
      rw [os_ct]; exact su_congr fun q => congrArg bi (mir_OL h.near q s).symm
    have := h.kl
    omega
  have k : lf (LB D sb) x ≤ (su fun w => bi (LB D sb w x && (!OR (gb sb) (ga sa) (off D sb sa) w s && decide (xr (gb sb) (ga sa) (off D sb sa) w = 0)))) + (su fun v => bi (Nat.beq (gb sb v) c && !decide ((b : Int) ≤ 40 * rg (LB D sb) v)))
      + (su fun w => bi (Nat.beq (gb sb w) c && (decide ((b : Int) ≤ 40 * rg (LB D sb) w) && !decide (xr (gb sb) (ga sa) (off D sb sa) w = 0)))) + su fun w => bi (OR (gb sb) (ga sa) (off D sb sa) w s) := by
    unfold lf
    rw [← su_add, ← su_add, ← su_add]
    refine su_le fun w => ?_
    cases r : LB D sb w x
    · have n1 := bi_nonneg (Nat.beq (gb sb w) c && !decide ((b : Int) ≤ 40 * rg (LB D sb) w))
      have n2 := bi_nonneg (Nat.beq (gb sb w) c && (decide ((b : Int) ≤ 40 * rg (LB D sb) w) && !decide (xr (gb sb) (ga sa) (off D sb sa) w = 0)))
      have n3 := bi_nonneg (OR (gb sb) (ga sa) (off D sb sa) w s)
      rw [Bool.false_and, bi_false (p := false) rfl]; omega
    · rw [(ob.grp w x r).trans jx, Nat.beq_refl]
      cases decide ((b : Int) ≤ 40 * rg (LB D sb) w) <;> cases decide (xr (gb sb) (ga sa) (off D sb sa) w = 0) <;> cases OR (gb sb) (ga sa) (off D sb sa) w s <;> decide
  omega
/-- the word of a vertex with normal edges and a vertex with several wrong edges -/
theorem many_num {y y' : Int} (_hy : 0 ≤ y) (_hy' : 0 ≤ y') : 4 * (y' + y - 1) ≤ wt3 (-2 - (0 + 0) + y') (0 + 0 + y) (0 - (y' + y) + 0) := by
  have h1 := mul_succ_nonneg (-2 - (0 + 0) + y')
  have h2 := mul_succ_nonneg (0 + 0 + y)
  have h3 := mul_pred_nonneg (y' + y - 1)
  have e : (0 - (y' + y) + 0) * (0 - (y' + y) + 0 + 1) = (y' + y - 1) * (y' + y - 1 - 1) + 2 * (y' + y - 1) := by grind
  unfold wt3
  omega
/-- **Every vertex of `A_{c+2}` with a wrong edge to `B_c`, except for the last one, costs something.** -/
theorem Cor3.dirty_pay (h : Cor3 R L a b D sb sa c μ τ β p s) {q P : Int} (hq : 8 ≤ q) (hL : 2 * q ≤ L) (hS : 5 * (q * SP D sb sa a b c) < a * b) (P0 : 0 ≤ P) (hP : 100 * P ≤ 60 * b) (U : Fin m → Bool)
    (hU : ∀ v, U v = true → ga sa v = pl c 2 ∧ cln D sb sa v = false ∧ (a : Int) ≤ q * rg (LA D sa) v) :
    2 * (b * su fun v => bi (U v)) + P * DN D sb sa c ≤ 4 * SQL D sb sa (pl c 2) + XT (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) a (2 - c) s := by
  have hN := h.near
  have hc := h.hc
  have oa := ord_a (D := D) hN.ra
  have ob := ord_b (D := D) hN.rb
  have pp := pl_12 hc
  have bz := h.drw.reg.sizes
  have r2 := h.drw.reg.few
  -- the last vertex
  obtain ⟨z, z1, z2⟩ := oa.rev.exists_first p
  have z1 : ga sa z = pl c 2 := z1.trans h.hp
  have z2 : rg (LA D sa) z = 0 := z2
  have tz := h.tz_many z1 z2
  obtain ⟨CZ, hCZ⟩ : ∃ CZ : Fin m → Fin n → Int, CZ = fun v x => bi (TZ D sb sa b c z x) * bi (Nat.beq (ga sa v) (pl c 2) && (!decide (z = v) && !Nat.beq (off D sb sa x v) 0)) := ⟨_, rfl⟩
  have CZ0 : ∀ v x, 0 ≤ CZ v x := fun v x => by rw [hCZ]; exact Int.mul_nonneg (bi_nonneg _) (bi_nonneg _)
  have key : ∀ v, 2 * (b * bi (U v)) + P * bi (Nat.beq (ga sa v) (pl c 2) && (!cln D sb sa v && decide (1 ≤ rg (LA D sa) v))) ≤ 4 * SKr D sb sa c v + P * su fun x => CZ v x := fun v => by
    have n1 := SKr_nonneg (D := D) (sb := sb) (sa := sa) (c := c) v
    have n2 : 0 ≤ P * su fun x => CZ v x := Int.mul_nonneg P0 (su_nonneg fun x => CZ0 v x)
    cases e : (Nat.beq (ga sa v) (pl c 2) && (!cln D sb sa v && decide (1 ≤ rg (LA D sa) v)))
    · have : U v = false := Bool.eq_false_iff.2 fun f => by
        obtain ⟨u1, u2, u3⟩ := hU v f
        have : 1 ≤ rg (LA D sa) v := by
          have rn := rg_nonneg (R := LA D sa) v
          rcases (by omega : rg (LA D sa) v = 0 ∨ 1 ≤ rg (LA D sa) v) with g | g
          · rw [g, Int.mul_zero] at u3; omega
          · exact g
        rw [u1, u2, Nat.beq_refl, decide_eq_true this] at e
        exact Bool.noConfusion e
      rw [this, bi_false (p := false) rfl, Int.mul_zero, Int.mul_zero]; omega
    · unfold cln at e
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, beq_iff] at e
      obtain ⟨iv, e2, e3⟩ := e
      rw [bi_true (p := true) rfl, Int.mul_one]
      have y0 : 0 ≤ yr (gb sb) (ga sa) (off D sb sa) v := su_nonneg fun _ => bi_nonneg _
      have ky := h.few_right iv e3
      have rz : LA D sa v z = true := by
        rcases oa.tot v z (iv.trans z1.symm) with g | g | g
        · subst g; omega
        · exact g
        · have := ex_su (P := fun y => LA D sa z y) g
          unfold rg at z2; omega
      obtain ⟨x, hx⟩ := su_exists (P := fun w => Nat.beq (gb sb w) (pl (ga sa v) 1) && !Nat.beq (off D sb sa w v) 0) (by unfold yr at y0 e2; omega)
      have hx := Bool.and_eq_true_iff.1 hx
      have jx := beq_iff.1 hx.1
      rw [iv, pp.2.2.1] at jx
      have f1 := not_beq_iff.1 hx.2
      have ub := bi_01 (U v)
      by_cases g : (b : Int) ≤ 4 * lf (LB D sb) x
      · have nu : U v = false := Bool.eq_false_iff.2 fun f => by
          obtain ⟨u1, u2, u3⟩ := hU v f
          have col : 2 * (q * wc (ga sa) (fun s v => off D sb sa v s) (pl c 2) x) ≤ a := by
            have x0 : 0 ≤ xl (gb sb) (ga sa) (off D sb sa) x := su_nonneg fun _ => bi_nonneg _
            have := Int.le_trans (Int.mul_le_mul_of_nonneg_right hL x0) (hN.left_b x (by omega))
            rw [Int.mul_assoc] at this
            unfold xl at this; rw [jx] at this; exact this
          have row : 100 * wr (gb sb) (fun s v => off D sb sa v s) c v ≤ b := by
            have := ky
            unfold yr at this; rw [iv, pp.2.2.1] at this; exact this
          have cl := conflict_one_q (f := fun s v => off D sb sa v s) oa ob (j := pl c 2) (i := c) (a := b) (b := a) (q := q) (by omega) (by omega) (by omega) iv jx f1 u3 (by omega) row col
          have le : (Q4 fun s t v w => bi (SK (ga sa) (gb sb) (LA D sa) (LB D sb) (fun s v => off D sb sa v s) (pl c 2) c s t v w)) ≤ SQL D sb sa (pl c 2) := h.skr_sum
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
          have p1 := Int.mul_le_mul_of_nonneg_left le (by omega : 0 ≤ q)
          have p2 := Int.mul_le_mul_of_nonneg_left x1 (by omega : 0 ≤ q)
          rw [Int.mul_left_comm] at p2
          rw [Int.mul_comm (a : Int)] at hS
          omega
        rw [nu, bi_false (p := false) rfl, Int.mul_zero, Int.mul_zero]
        by_cases f2 : off D sb sa x v = off D sb sa x z
        · -- both edges to `x` are wrong
          have t1 : TZ D sb sa b c z x = true := by
            unfold TZ
            rw [jx, Nat.beq_refl, decide_eq_true g, ← f2, beq_ne f1]; rfl
          have ne : z ≠ v := fun e => by subst e; rw [oa.irr] at rz; exact Bool.noConfusion rz
          have c1 : CZ v x = 1 := by
            rw [hCZ]; dsimp only
            rw [t1, iv, Nat.beq_refl, decide_eq_false ne, beq_ne f1]; rfl
          have c2 := su_ge (F := fun x => CZ v x) (CZ0 v) x
          have c3 := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ su fun x => CZ v x) P0
          omega
        · have k1 := h.skr_a iv jx rz f1 f2
          have k2 := skr_col (D := D) (sb := sb) (sa := sa) (c := c) v z x
          omega
      · have k1 := h.skr_b iv jx rz f1 (TZ D sb sa b c z) fun w r => by
          unfold TZ at r
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff] at r
          exact ⟨ob.of_lf (jx.trans r.1.symm) (by omega), not_beq_iff.1 r.2.2⟩
        have k2 := Int.mul_le_mul_of_nonneg_left ub.2 (by omega : 0 ≤ (b : Int))
        omega
  have k := su_le key
  rw [su_add, su_smul, su_smul, su_smul, su_add, su_smul, su_smul] at k
  have k : 2 * (b * su fun v => bi (U v)) + P * DN D sb sa c ≤ 4 * (su fun v => SKr D sb sa c v) + P * su fun v => su fun x => CZ v x := k
  have k1 := h.skr_sum
  -- the words of `B_c`
  have k2 : P * (su fun v => su fun x => CZ v x) ≤ XT (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) a (2 - c) s := by
    rw [mir_XT hN hc, su_comm fun v x => CZ v x, ← su_smul]
    refine su_le fun x => ?_
    have n0 : 0 ≤ su fun w => bi (LB D sb w x) * (bi (Nat.beq (gb sb x) c && (!OR (gb sb) (ga sa) (off D sb sa) w s && decide (xr (gb sb) (ga sa) (off D sb sa) w = 0))) * XB D sb sa a w x) :=
      su_nonneg fun w => Int.mul_nonneg (bi_nonneg _) (Int.mul_nonneg (bi_nonneg _) (XB_nonneg _ _))
    rw [hCZ]
    dsimp only
    rw [su_smul]
    cases t1 : TZ D sb sa b c z x
    · rw [bi_false (p := false) rfl, Int.zero_mul, Int.mul_zero]; exact n0
    · rw [bi_true (p := true) rfl, Int.one_mul]
      unfold TZ at t1
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff] at t1
      obtain ⟨jx, g, f1⟩ := t1
      have gm := h.good_many jx g
      -- the number of wrong edges
      have e1 : (su fun v => bi (Nat.beq (ga sa v) (pl c 2) && (!decide (z = v) && !Nat.beq (off D sb sa x v) 0))) + 1 = xl (gb sb) (ga sa) (off D sb sa) x := by
        rw [← su_eq1 z]
        unfold xl
        rw [← su_add]
        refine su_congr fun v => ?_
        rw [jx]
        by_cases e : z = v
        · subst e
          rw [z1, Nat.beq_refl, decide_eq_true rfl, f1]; rfl
        · rw [decide_eq_false e]
          cases Nat.beq (ga sa v) (pl c 2) <;> cases Nat.beq (off D sb sa x v) 0 <;> rfl
      obtain ⟨Y, hY⟩ : ∃ Y, Y = su fun v => bi (Nat.beq (ga sa v) (pl c 2) && (!decide (z = v) && !Nat.beq (off D sb sa x v) 0)) := ⟨_, rfl⟩
      have Y0 : 0 ≤ Y := by rw [hY]; exact su_nonneg fun _ => bi_nonneg _
      rw [← hY] at e1 ⊢
      have ex := edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) x
      have xe := xl_eq (off_lt D sb sa) (J := gb sb) (I := ga sa) x
      have k3 : (su fun w => bi (LB D sb w x && (!OR (gb sb) (ga sa) (off D sb sa) w s && decide (xr (gb sb) (ga sa) (off D sb sa) w = 0)))) * (4 * Y) ≤
          su fun w => bi (LB D sb w x) * (bi (Nat.beq (gb sb x) c && (!OR (gb sb) (ga sa) (off D sb sa) w s && decide (xr (gb sb) (ga sa) (off D sb sa) w = 0))) * XB D sb sa a w x) := by
        rw [← su_smul']
        refine su_le fun w => ?_
        rw [bi_and, Int.mul_assoc, jx, Nat.beq_refl, Bool.true_and]
        refine bi_mul_le fun r => bi_mul_le fun r' => ?_
        have r' := of_decide_eq_true (Bool.and_eq_true_iff.1 r').2
        have ew := no_edges.1 r'
        rw [h.XB0 r ((ob.grp w x r).trans jx), ew.1, ew.2]
        have := many_num ex.2.2.1 ex.2.2.2
        omega
      refine Int.le_trans ?_ k3
      have k4 := Int.mul_le_mul_of_nonneg_right (by omega : P ≤ 4 * su fun w => bi (LB D sb w x && (!OR (gb sb) (ga sa) (off D sb sa) w s && decide (xr (gb sb) (ga sa) (off D sb sa) w = 0)))) Y0
      refine Int.le_trans k4 (Int.le_of_eq ?_)
      grind
  omega
end
end BookCrossing.Stable
