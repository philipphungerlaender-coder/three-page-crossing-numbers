import BookCrossing.Square.Pairs
/-!
# Two vertices of `A_c` with several wrong edges to the right neighbour

Let `y` be the first vertex of `B_{c+1}`, and let it have exactly one wrong edge to `A_{c+1}`, with `f = 2`. Two vertices of `A_c` with at least two wrong edges to `B_{c+1}` cost at least one crossing, and at least two if both have two wrong edges with `f = 1` (`Cor3.pair_pay`).
These crossings belong to the words of `y` (`XY`) and to the additional crossings of `A_c` and `B_{c+1}` (`SQL c`). `Cor3.col_sum` is the sum over all pairs.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

/-- two terms of a sum -/
theorem su_ge_two {n : Nat} {F : Fin n → Int} (hF : ∀ x, 0 ≤ F x) {v w : Fin n} (h : v ≠ w) : F v + F w ≤ su F := by
  rw [← su_eq v F, ← su_eq w F, ← su_add]
  refine su_le fun x => ?_
  have := hF x
  by_cases e : v = x
  · have e' : w ≠ x := fun g => h (e.trans g.symm)
    rw [decide_eq_true e, decide_eq_false e', bi_true (p := true) rfl, bi_false (p := false) rfl]; omega
  · by_cases e' : w = x
    · rw [decide_eq_true e', decide_eq_false e, bi_true (p := true) rfl, bi_false (p := false) rfl]; omega
    · rw [decide_eq_false e', decide_eq_false e, bi_false (p := false) rfl]; omega
/-- two wrong edges at the same vertex: 2 if they have the same page, and 1 otherwise -/
def ch (f g : Nat) : Int := bi (!Nat.beq f 0 && !Nat.beq g 0) + bi (!Nat.beq f 0 && Nat.beq f g)
theorem ch_nonneg (f g : Nat) : 0 ≤ ch f g := Int.add_nonneg (bi_nonneg _) (bi_nonneg _)
/-- the additional crossings of two vertices with the edges `f1`, `f0` and `f4` -/
def sv (f1 f0 f4 : Nat) : Int := bi (slk f0 f1 f4) + bi (slk f0 f1 f4 && Nat.beq f1 f4)
/-- the cases of two vertices with a wrong edge each -/
theorem two_cols : ∀ f g f' g' : Fin 3, f.val ≠ 0 → g'.val ≠ 0 →
    (1 ≤ ch f g + ch f' g' + sv f f' g' ∧ (f.val = 1 → g'.val = 1 → 2 ≤ ch f g + ch f' g' + sv f f' g')) ∧
    (1 ≤ ch f g + ch f' g' + sv f' f g ∧ (f.val = 1 → g'.val = 1 → 2 ≤ ch f g + ch f' g' + sv f' f g)) := by decide
theorem ch_split : ∀ f g : Fin 3, ch f g = (bi (Nat.beq f 2) * bi (Nat.beq g 2) + bi (Nat.beq f 2) * bi (Nat.beq g 2)) + (bi (Nat.beq f 1) * bi (Nat.beq g 1) + bi (Nat.beq f 1) * bi (Nat.beq g 1))
    + (bi (Nat.beq f 2) * bi (Nat.beq g 1) + bi (Nat.beq f 1) * bi (Nat.beq g 2)) := by decide
theorem one_col : ∀ f g : Fin 3, f.val ≠ 0 → g.val ≠ 0 → 1 ≤ ch f g ∧ (f.val = 1 → g.val = 1 → 2 ≤ ch f g) := by decide

section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int} {p s : Fin m}
/-- two vertices of a group in one of its parts; one of them is not the first vertex `y` -/
theorem two_in {n : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool} (h : Ord J R) {y : Fin n} (ly : lf R y = 0) (P : Fin n → Bool) (hP : ∀ w, P w = true → J w = J y) (k : 2 ≤ su fun w => bi (P w)) : ∃ w, R y w = true ∧ P w = true := by
  have k1 : (su fun w => bi (P w)) ≤ (su fun w => bi (R y w && P w)) + su fun w => bi (decide (y = w)) := by
    rw [← su_add]
    refine su_le fun w => ?_
    cases e : P w
    · exact Int.add_nonneg (bi_nonneg _) (bi_nonneg _)
    · rcases h.tot y w (hP w e).symm with g | g | g
      · rw [decide_eq_true g]; have := bi_nonneg (R y w && true); rw [bi_true (p := true) rfl]; omega
      · rw [g]; have := bi_nonneg (decide (y = w)); rw [Bool.true_and, bi_true (p := true) rfl]; omega
      · have := ex_su (P := fun u => R u y) g
        unfold lf at ly; omega
  rw [su_eq1] at k1
  obtain ⟨w, hw⟩ := su_exists (by omega : 1 ≤ su fun w => bi (R y w && P w))
  exact ⟨w, Bool.and_eq_true_iff.1 hw⟩
/-- the additional crossings of two vertices of `B_{c+1}` and two vertices of `A_c` -/
theorem Cor3.sl_val (h : Cor3 R L a b D sb sa c μ τ β p s) {v w : Fin n} {x z : Fin m} (r : LB D sb v w = true) (r' : LA D sa x z = true) (jv : gb sb v = pl c 1) (ix : ga sa x = c) :
    bi (SL D sb sa v w x z) + bi (SL2 D sb sa v w x z) = sv (off D sb sa v x) (off D sb sa w x) (off D sb sa w z) := by
  have iz := ((ord_a (D := D) h.near.ra).grp x z r').symm.trans ix
  have e : SL D sb sa v w x z = slk (off D sb sa w x) (off D sb sa v x) (off D sb sa w z) := by
    unfold SL nL
    rw [nov_false h.hI, r, r', jv, ix, iz, Nat.beq_refl]; rfl
  unfold SL2 sv
  rw [e]
/-- what two vertices of `A_c` cost -/
def CP (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (y : Fin n) (x z : Fin m) : Int :=
  (su fun w => bi (LB D sb y w) * ch (off D sb sa w x) (off D sb sa w z)) + su fun v => su fun w => bi (SL D sb sa v w x z) + bi (SL2 D sb sa v w x z)
/-- **Two vertices of `A_c` with at least two wrong edges to `B_{c+1}`** cost at least one crossing, and at least two if they have two wrong edges with `f = 1` each. -/
theorem Cor3.pair_pay (h : Cor3 R L a b D sb sa c μ τ β p s) {y : Fin n} (jy : gb sb y = pl c 1) (ly : lf (LB D sb) y = 0) {x z : Fin m} (r : LA D sa x z = true) (ix : ga sa x = c) :
    bi (decide (2 ≤ mu (gb sb) (ga sa) (off D sb sa) x) && decide (2 ≤ mu (gb sb) (ga sa) (off D sb sa) z)) + bi (decide (2 ≤ yr (gb sb) (ga sa) (off D sb sa) x) && decide (2 ≤ yr (gb sb) (ga sa) (off D sb sa) z)) ≤ CP D sb sa y x z := by
  have ob := ord_b (D := D) h.near.rb
  have iz := ((ord_a (D := D) h.near.ra).grp x z r).symm.trans ix
  have c0 : ∀ w, 0 ≤ bi (LB D sb y w) * ch (off D sb sa w x) (off D sb sa w z) := fun w => Int.mul_nonneg (bi_nonneg _) (ch_nonneg _ _)
  have s0 : ∀ v w, 0 ≤ bi (SL D sb sa v w x z) + bi (SL2 D sb sa v w x z) := fun v w => Int.add_nonneg (bi_nonneg _) (bi_nonneg _)
  have n0 := su_nonneg c0
  have n1 : 0 ≤ su fun v => su fun w => bi (SL D sb sa v w x z) + bi (SL2 D sb sa v w x z) := su_nonneg fun v => su_nonneg fun w => s0 v w
  -- a wrong edge of a vertex of `A_c`, with `f = 1` if there are two of them
  have ex : ∀ t, ga sa t = c → 2 ≤ yr (gb sb) (ga sa) (off D sb sa) t → ∃ w, LB D sb y w = true ∧ off D sb sa w t ≠ 0 ∧ (2 ≤ mu (gb sb) (ga sa) (off D sb sa) t → off D sb sa w t = 1) := fun t it k => by
    by_cases g : 2 ≤ mu (gb sb) (ga sa) (off D sb sa) t
    · obtain ⟨w, w1, w2⟩ := two_in ob ly (fun w => Nat.beq (gb sb w) (pl (ga sa t) 1) && Nat.beq (off D sb sa w t) 1) (fun w e => by rw [jy, ← it]; exact beq_iff.1 (Bool.and_eq_true_iff.1 e).1) g
      have w3 := beq_iff.1 (Bool.and_eq_true_iff.1 w2).2
      exact ⟨w, w1, by omega, fun _ => w3⟩
    · obtain ⟨w, w1, w2⟩ := two_in ob ly (fun w => Nat.beq (gb sb w) (pl (ga sa t) 1) && !Nat.beq (off D sb sa w t) 0) (fun w e => by rw [jy, ← it]; exact beq_iff.1 (Bool.and_eq_true_iff.1 e).1) k
      exact ⟨w, w1, not_beq_iff.1 (Bool.and_eq_true_iff.1 w2).2, fun e => absurd e g⟩
  have my : ∀ t, mu (gb sb) (ga sa) (off D sb sa) t ≤ yr (gb sb) (ga sa) (off D sb sa) t := fun t => by
    have e1 := yr_eq (off_lt D sb sa) (J := gb sb) (I := ga sa) t
    have e2 := edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) t
    omega
  have mx := my x
  have mz := my z
  unfold CP
  by_cases g : 2 ≤ yr (gb sb) (ga sa) (off D sb sa) x ∧ 2 ≤ yr (gb sb) (ga sa) (off D sb sa) z
  · obtain ⟨w, w1, w2, w3⟩ := ex x ix g.1
    obtain ⟨w', w1', w2', w3'⟩ := ex z iz g.2
    have jw := (ob.grp y w w1).symm.trans jy
    have jw' := (ob.grp y w' w1').symm.trans jy
    -- it is enough to have 1, or 2 for two vertices with two edges with `f = 1`
    have fin : ∀ X : Int, 1 ≤ X → (off D sb sa w x = 1 → off D sb sa w' z = 1 → 2 ≤ X) →
        bi (decide (2 ≤ mu (gb sb) (ga sa) (off D sb sa) x) && decide (2 ≤ mu (gb sb) (ga sa) (off D sb sa) z)) + bi (decide (2 ≤ yr (gb sb) (ga sa) (off D sb sa) x) && decide (2 ≤ yr (gb sb) (ga sa) (off D sb sa) z)) ≤ X := fun X h1 h2 => by
      rw [decide_eq_true g.1, decide_eq_true g.2]
      by_cases f : 2 ≤ mu (gb sb) (ga sa) (off D sb sa) x ∧ 2 ≤ mu (gb sb) (ga sa) (off D sb sa) z
      · have := h2 (w3 f.1) (w3' f.2)
        rw [decide_eq_true f.1, decide_eq_true f.2]; exact this
      · have e : (decide (2 ≤ mu (gb sb) (ga sa) (off D sb sa) x) && decide (2 ≤ mu (gb sb) (ga sa) (off D sb sa) z)) = false := Bool.eq_false_iff.2 fun e => f ⟨of_decide_eq_true (Bool.and_eq_true_iff.1 e).1, of_decide_eq_true (Bool.and_eq_true_iff.1 e).2⟩
        rw [e]; exact h1
    by_cases e : w = w'
    · subst e
      have k := su_ge c0 w
      rw [w1, bi_true (p := true) rfl, Int.one_mul] at k
      have o := one_col ⟨_, off_lt D sb sa w x⟩ ⟨_, off_lt D sb sa w z⟩ w2 w2'
      dsimp only at o
      exact fin _ (by omega) fun e1 e2 => by have := o.2 e1 e2; omega
    · have k := su_ge_two c0 e
      rw [w1, w1', bi_true (p := true) rfl, Int.one_mul, Int.one_mul] at k
      have o := two_cols ⟨_, off_lt D sb sa w x⟩ ⟨_, off_lt D sb sa w z⟩ ⟨_, off_lt D sb sa w' x⟩ ⟨_, off_lt D sb sa w' z⟩ w2 w2'
      dsimp only at o
      rcases ob.tot w w' (jw.trans jw'.symm) with f | f | f
      · exact absurd f e
      · have q := su_ge2 (F := fun v w => bi (SL D sb sa v w x z) + bi (SL2 D sb sa v w x z)) s0 w w'
        rw [h.sl_val f r jw ix] at q
        exact fin _ (by omega) fun e1 e2 => by have := o.1.2 e1 e2; omega
      · have q := su_ge2 (F := fun v w => bi (SL D sb sa v w x z) + bi (SL2 D sb sa v w x z)) s0 w' w
        rw [h.sl_val f r jw' ix] at q
        exact fin _ (by omega) fun e1 e2 => by have := o.2.2 e1 e2; omega
  · have e1 : (decide (2 ≤ yr (gb sb) (ga sa) (off D sb sa) x) && decide (2 ≤ yr (gb sb) (ga sa) (off D sb sa) z)) = false := Bool.eq_false_iff.2 fun e => g ⟨of_decide_eq_true (Bool.and_eq_true_iff.1 e).1, of_decide_eq_true (Bool.and_eq_true_iff.1 e).2⟩
    have e2 : (decide (2 ≤ mu (gb sb) (ga sa) (off D sb sa) x) && decide (2 ≤ mu (gb sb) (ga sa) (off D sb sa) z)) = false := Bool.eq_false_iff.2 fun e => g ⟨by have := of_decide_eq_true (Bool.and_eq_true_iff.1 e).1; omega, by have := of_decide_eq_true (Bool.and_eq_true_iff.1 e).2; omega⟩
    rw [e1, e2, bi_false (p := false) rfl]; omega

/-- the pairs of wrong edges at a vertex of `B_{c+1}` -/
theorem Cor3.qd_ge (h : Cor3 R L a b D sb sa c μ τ β p s) {w : Fin n} (jw : gb sb w = pl c 1) :
    (su fun x => su fun z => bi (LA D sa x z) * (bi (Nat.beq (ga sa x) c) * ch (off D sb sa w x) (off D sb sa w z))) ≤ qd D sb sa w := by
  have oa := ord_a (D := D) h.near.ra
  have pp := pl_12 h.hc
  have z0 : ∀ (f : Nat) (x : Fin m), ga sa x ≠ c → bi (Nat.beq (ga sa x) (pl (gb sb w) 2) && Nat.beq (off D sb sa w x) f) = 0 := fun f x e => by rw [jw, pp.2.1, beq_ne e]; rfl
  have p1 := oa.prod _ _ c (z0 2) (z0 2)
  have p2 := oa.prod _ _ c (z0 1) (z0 1)
  have p3 := oa.prod _ _ c (z0 2) (z0 1)
  have q1 : 0 ≤ su fun x => bi (Nat.beq (ga sa x) (pl (gb sb w) 2) && Nat.beq (off D sb sa w x) 2) * bi (Nat.beq (ga sa x) (pl (gb sb w) 2) && Nat.beq (off D sb sa w x) 2) := su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (bi_nonneg _)
  have q2 : 0 ≤ su fun x => bi (Nat.beq (ga sa x) (pl (gb sb w) 2) && Nat.beq (off D sb sa w x) 1) * bi (Nat.beq (ga sa x) (pl (gb sb w) 2) && Nat.beq (off D sb sa w x) 1) := su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (bi_nonneg _)
  have q3 : 0 ≤ su fun x => bi (Nat.beq (ga sa x) (pl (gb sb w) 2) && Nat.beq (off D sb sa w x) 2) * bi (Nat.beq (ga sa x) (pl (gb sb w) 2) && Nat.beq (off D sb sa w x) 1) := su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (bi_nonneg _)
  have key : (su fun x => su fun z => bi (LA D sa x z) * (bi (Nat.beq (ga sa x) c) * ch (off D sb sa w x) (off D sb sa w z))) ≤
      (su fun x => su fun z => bi (LA D sa x z) * (bi (Nat.beq (ga sa x) (pl (gb sb w) 2) && Nat.beq (off D sb sa w x) 2) * bi (Nat.beq (ga sa z) (pl (gb sb w) 2) && Nat.beq (off D sb sa w z) 2) + bi (Nat.beq (ga sa x) (pl (gb sb w) 2) && Nat.beq (off D sb sa w x) 2) * bi (Nat.beq (ga sa z) (pl (gb sb w) 2) && Nat.beq (off D sb sa w z) 2)))
      + (su fun x => su fun z => bi (LA D sa x z) * (bi (Nat.beq (ga sa x) (pl (gb sb w) 2) && Nat.beq (off D sb sa w x) 1) * bi (Nat.beq (ga sa z) (pl (gb sb w) 2) && Nat.beq (off D sb sa w z) 1) + bi (Nat.beq (ga sa x) (pl (gb sb w) 2) && Nat.beq (off D sb sa w x) 1) * bi (Nat.beq (ga sa z) (pl (gb sb w) 2) && Nat.beq (off D sb sa w z) 1)))
      + su fun x => su fun z => bi (LA D sa x z) * (bi (Nat.beq (ga sa x) (pl (gb sb w) 2) && Nat.beq (off D sb sa w x) 2) * bi (Nat.beq (ga sa z) (pl (gb sb w) 2) && Nat.beq (off D sb sa w z) 1) + bi (Nat.beq (ga sa x) (pl (gb sb w) 2) && Nat.beq (off D sb sa w x) 1) * bi (Nat.beq (ga sa z) (pl (gb sb w) 2) && Nat.beq (off D sb sa w z) 2)) := by
    rw [← su_add, ← su_add]
    refine su_le fun x => ?_
    rw [← su_add, ← su_add]
    refine su_le fun z => ?_
    rw [← Int.mul_add, ← Int.mul_add]
    cases r : LA D sa x z
    · rw [bi_false (p := false) rfl, Int.zero_mul, Int.zero_mul]; exact Int.le_refl _
    · refine Int.mul_le_mul_of_nonneg_left ?_ (bi_nonneg _)
      rw [← oa.grp x z r, jw, pp.2.1]
      by_cases e : ga sa x = c
      · rw [e, Nat.beq_refl, bi_true (p := true) rfl, Int.one_mul, ch_split ⟨_, off_lt D sb sa w x⟩ ⟨_, off_lt D sb sa w z⟩]
        simp only [Bool.true_and]; exact Int.le_refl _
      · rw [beq_ne e]; simp only [Bool.false_and, bi_false (p := false) rfl, Int.zero_mul]; exact Int.le_refl _
  unfold qd lam lam'
  omega
/-- the vertices of `A_c` with two wrong edges with `f = 1`, or with any two wrong edges, to the right neighbour -/
def ty1 (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (x : Fin m) : Bool := decide (2 ≤ mu (gb sb) (ga sa) (off D sb sa) x)
def tw1 (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (x : Fin m) : Bool := decide (2 ≤ yr (gb sb) (ga sa) (off D sb sa) x)
/-- the vertices of `A_c` with two wrong edges with `f = 2` to the left neighbour -/
def ty0 (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (x : Fin m) : Bool := decide (2 ≤ sig (gb sb) (ga sa) (off D sb sa) x)
/-- **The sum over all pairs of vertices of `A_c`** -/
theorem Cor3.col_sum (h : Cor3 R L a b D sb sa c μ τ β p s) {y : Fin n} (gy : gd D sb sa c y = true) (ly : lf (LB D sb) y = 0) :
    4 * (su fun x => su fun z => bi (LA D sa x z) * (bi (Nat.beq (ga sa x) c) * (bi (ty1 D sb sa x && ty1 D sb sa z) + bi (tw1 D sb sa x && tw1 D sb sa z)))) ≤ XY D sb sa c + 4 * SQL D sb sa c := by
  have ob := ord_b (D := D) h.near.rb
  have jy := (gd_iff.1 gy).1
  -- the words of `y`
  have k1 : 4 * (su fun w => bi (LB D sb y w) * su fun x => su fun z => bi (LA D sa x z) * (bi (Nat.beq (ga sa x) c) * ch (off D sb sa w x) (off D sb sa w z))) ≤ XY D sb sa c := by
    refine Int.le_trans ?_ (su_ge (F := fun v => su fun w => bi (LB D sb v w) * (bi (gd D sb sa c v) * (4 * qd D sb sa w))) (fun _ => su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (Int.mul_nonneg (bi_nonneg _) (Int.mul_nonneg (by decide) (qd_nonneg _)))) y)
    rw [← su_smul]
    refine su_le fun w => ?_
    rw [Int.mul_left_comm, gy, bi_true (p := true) rfl, Int.one_mul]
    refine bi_mul_le fun r => ?_
    have := h.qd_ge ((ob.grp y w r).symm.trans jy)
    omega
  -- the additional crossings
  have k2 : (su fun x => su fun z => bi (LA D sa x z) * (bi (Nat.beq (ga sa x) c) * su fun v => su fun w => bi (SL D sb sa v w x z) + bi (SL2 D sb sa v w x z))) ≤ SQL D sb sa c := by
    unfold SQL
    rw [q4_out fun v w s t => bi (Nat.beq (ga sa s) c) * (bi (SL D sb sa v w s t) + bi (SL2 D sb sa v w s t))]
    refine su_le fun x => su_le fun z => ?_
    have n0 : 0 ≤ su fun v => su fun w => bi (SL D sb sa v w x z) + bi (SL2 D sb sa v w x z) := su_nonneg fun _ => su_nonneg fun _ => Int.add_nonneg (bi_nonneg _) (bi_nonneg _)
    have k := Int.mul_le_mul_of_nonneg_right (bi_01 (LA D sa x z)).2 (Int.mul_nonneg (bi_nonneg (Nat.beq (ga sa x) c)) n0)
    rw [Int.one_mul] at k
    refine Int.le_trans k (Int.le_of_eq ?_)
    rw [← su_smul]
    exact su_congr fun v => (su_smul _ _).symm
  -- the sum in another order
  have e : (su fun w => bi (LB D sb y w) * su fun x => su fun z => bi (LA D sa x z) * (bi (Nat.beq (ga sa x) c) * ch (off D sb sa w x) (off D sb sa w z))) =
      su fun x => su fun z => bi (LA D sa x z) * (bi (Nat.beq (ga sa x) c) * su fun w => bi (LB D sb y w) * ch (off D sb sa w x) (off D sb sa w z)) := by
    rw [su_congr fun w => (su_smul _ _).symm, su_comm fun w x => bi (LB D sb y w) * su fun z => bi (LA D sa x z) * (bi (Nat.beq (ga sa x) c) * ch (off D sb sa w x) (off D sb sa w z))]
    refine su_congr fun x => ?_
    rw [su_congr fun w => (su_smul _ _).symm, su_comm fun w z => bi (LB D sb y w) * (bi (LA D sa x z) * (bi (Nat.beq (ga sa x) c) * ch (off D sb sa w x) (off D sb sa w z)))]
    refine su_congr fun z => ?_
    rw [← su_smul, ← su_smul]
    exact su_congr fun w => by grind
  rw [e] at k1
  have k3 : (su fun x => su fun z => bi (LA D sa x z) * (bi (Nat.beq (ga sa x) c) * (bi (ty1 D sb sa x && ty1 D sb sa z) + bi (tw1 D sb sa x && tw1 D sb sa z)))) ≤
      (su fun x => su fun z => bi (LA D sa x z) * (bi (Nat.beq (ga sa x) c) * su fun w => bi (LB D sb y w) * ch (off D sb sa w x) (off D sb sa w z)))
        + su fun x => su fun z => bi (LA D sa x z) * (bi (Nat.beq (ga sa x) c) * su fun v => su fun w => bi (SL D sb sa v w x z) + bi (SL2 D sb sa v w x z)) := by
    rw [← su_add]
    refine su_le fun x => ?_
    rw [← su_add]
    refine su_le fun z => ?_
    rw [← Int.mul_add, ← Int.mul_add]
    exact bi_mul_le fun r => bi_mul_le fun i => h.pair_pay jy ly r (beq_iff.1 i)
  omega
end
end BookCrossing.Stable
