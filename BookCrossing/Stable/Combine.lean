import BookCrossing.Stable.Collect
/-!
# Wrong edges between opposite groups are more expensive than everything they can save
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem add_sub_self (x y : Int) : x + (y - x) = y := by omega
theorem pl_lt (x d : Nat) : pl x d < 3 := Nat.mod_lt _ (by decide)

section
variable {L a b : Nat} {D : BookDrawing (3 * a) (3 * b) 3} {sb : Fin (3 * b) → Nat} {sa : Fin (3 * a) → Nat}
/-- size of a group of the first part minus `a` -/
def ex (a : Nat) (sa : Fin (3 * a) → Nat) (i : Nat) : Int := gs (ga sa) i - a
/-- size of a group of the second part minus `b` -/
def hx (b : Nat) (sb : Fin (3 * b) → Nat) (j : Nat) : Int := gs (gb sb) j - b
/-- half of the sum of the absolute values -/
def xi (a : Nat) (sa : Fin (3 * a) → Nat) : Int := pos (ex a sa 0) + pos (ex a sa 1) + pos (ex a sa 2)
def eta (b : Nat) (sb : Fin (3 * b) → Nat) : Int := pos (hx b sb 0) + pos (hx b sb 1) + pos (hx b sb 2)

/-- the sum over the groups -/
theorem sum_groups {n : Nat} {J : Fin n → Nat} (hJ : ∀ w, J w < 3) (G : Nat → Int) : (su fun v => G (J v)) = gs J 0 * G 0 + gs J 1 * G 1 + gs J 2 * G 2 := by
  unfold gs
  rw [← su_smul', ← su_smul', ← su_smul', ← su_add, ← su_add]
  refine su_congr fun v => ?_
  rcases (by have := hJ v; omega : J v = 0 ∨ J v = 1 ∨ J v = 2) with e | e | e <;> rw [e]
  · show G 0 = 1 * G 0 + 0 * G 1 + 0 * G 2; omega
  · show G 1 = 0 * G 0 + 1 * G 1 + 0 * G 2; omega
  · show G 2 = 0 * G 0 + 0 * G 1 + 1 * G 2; omega
theorem size_sum {n : Nat} {J : Fin n → Nat} (hJ : ∀ w, J w < 3) : gs J 0 + gs J 1 + gs J 2 = n := by
  have := sum_groups hJ fun _ => 1
  rw [su_const] at this; omega
theorem abs_le {x y z : Int} (h : x + y + z = 0) : -(pos x + pos y + pos z) ≤ x ∧ x ≤ pos x + pos y + pos z := by
  have h1 := le_pos x
  have h2 := le_pos y
  have h3 := le_pos z
  have h4 := pos_nonneg x
  have h5 := pos_nonneg y
  have h6 := pos_nonneg z
  omega
theorem Near.ex_sum (h : Near L a b D sb sa) : ex a sa 0 + ex a sa 1 + ex a sa 2 = 0 := by
  have := size_sum h.ga_lt; unfold ex; omega
theorem hx_sum (b : Nat) (sb : Fin (3 * b) → Nat) : hx b sb 0 + hx b sb 1 + hx b sb 2 = 0 := by
  have := size_sum (gb_lt sb); unfold hx; omega
theorem Near.ex_le (h : Near L a b D sb sa) {i : Nat} (hi : i < 3) : -(xi a sa) ≤ ex a sa i ∧ ex a sa i ≤ xi a sa := by
  have s := h.ex_sum
  unfold xi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · exact abs_le s
  · have := abs_le (x := ex a sa 1) (y := ex a sa 0) (z := ex a sa 2) (by omega); omega
  · have := abs_le (x := ex a sa 2) (y := ex a sa 0) (z := ex a sa 1) (by omega); omega
theorem hx_le {j : Nat} (hj : j < 3) : -(eta b sb) ≤ hx b sb j ∧ hx b sb j ≤ eta b sb := by
  have s := hx_sum b sb
  unfold eta
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · exact abs_le s
  · have := abs_le (x := hx b sb 1) (y := hx b sb 0) (z := hx b sb 2) (by omega); omega
  · have := abs_le (x := hx b sb 2) (y := hx b sb 0) (z := hx b sb 1) (by omega); omega
theorem Near.xi_small (h : Near L a b D sb sa) (hL : 1000 ≤ L) : 0 ≤ xi a sa ∧ 100 * xi a sa ≤ a := by
  have h0 := h.sa_int hL (by decide : 0 < 3)
  have h1 := h.sa_int hL (by decide : 1 < 3)
  have h2 := h.sa_int hL (by decide : 2 < 3)
  have g := fun i => pos_nonneg (ex a sa i)
  have f : ∀ i, 1000 * gs (ga sa) i ≤ 1001 * a → 1000 * pos (ex a sa i) ≤ a := by
    intro i r; unfold pos ex; split <;> omega
  have f0 := f 0 h0.2
  have f1 := f 1 h1.2
  have f2 := f 2 h2.2
  have g0 := g 0
  have g1 := g 1
  have g2 := g 2
  unfold xi; omega
theorem Near.eta_small (h : Near L a b D sb sa) (hL : 1000 ≤ L) : 0 ≤ eta b sb ∧ 100 * eta b sb ≤ b := by
  have h0 := h.sb_int hL (by decide : 0 < 3)
  have h1 := h.sb_int hL (by decide : 1 < 3)
  have h2 := h.sb_int hL (by decide : 2 < 3)
  have g := fun i => pos_nonneg (hx b sb i)
  have f : ∀ i, 1000 * gs (gb sb) i ≤ 1001 * b → 1000 * pos (hx b sb i) ≤ b := by
    intro i r; unfold pos hx; split <;> omega
  have f0 := f 0 h0.2
  have f1 := f 1 h1.2
  have f2 := f 2 h2.2
  have g0 := g 0
  have g1 := g 1
  have g2 := g 2
  unfold eta; omega

/-! ## Wrong edges to the neighbours of the vertices on one side -/
theorem eighth {L : Nat} (hL : 1000 ≤ L) {X A l : Int} (hX : 0 ≤ X) (hA : 0 ≤ A) (hl : 0 ≤ l) (h : (L : Int) * X ≤ 2 * A * l) : 8 * X ≤ A * l := by
  have h1 : 1000 * X ≤ L * X := Int.mul_le_mul_of_nonneg_right (by omega) hX
  have h2 := Int.mul_nonneg hA hl
  have h3 : 2 * A * l = 2 * (A * l) := Int.mul_assoc _ _ _
  omega
theorem Near.sb_L (h : Near L a b D sb sa) (q : Fin (3 * b)) : (L : Int) * b ≤ L * gs (gb sb) (gb sb q) + b := by
  have := (h.sizeb _ (gb_lt sb q)).2
  rw [← gs_count]; exact_mod_cast this
theorem Near.sa_L (h : Near L a b D sb sa) (p : Fin (3 * a)) : (L : Int) * a ≤ L * gs (ga sa) (ga sa p) + a := by
  have := (h.sizea _ (h.ga_lt p)).2
  rw [← gs_count]; exact_mod_cast this
theorem Near.xr_le (h : Near L a b D sb sa) (hL : 1000 ≤ L) (hb : 100 ≤ b) (q : Fin (3 * b)) :
    8 * (su fun w => bi (LB D sb w q) * xr (gb sb) (ga sa) (off D sb sa) w) ≤ a * lf (LB D sb) q := by
  have p0 : ∀ w, 0 ≤ xr (gb sb) (ga sa) (off D sb sa) w := fun w => su_nonneg fun _ => bi_nonneg _
  refine eighth hL (su_nonneg fun w => Int.mul_nonneg (bi_nonneg _) (p0 w)) (by omega) (lf_nonneg q) ?_
  refine (ord_b h.rb).before _ p0 (by omega) (by omega) (by omega : (4 : Int) ≤ b) (fun w g => h.right_b w g) (Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun w => su_le fun t => bi_le fun r => ?_) (by omega)) h.total') q (h.sb_L q)
  exact (Bool.and_eq_true_iff.1 r).2
theorem Near.xl_le (h : Near L a b D sb sa) (hL : 1000 ≤ L) (hb : 100 ≤ b) (q : Fin (3 * b)) :
    8 * (su fun w => bi (LB D sb q w) * xl (gb sb) (ga sa) (off D sb sa) w) ≤ a * rg (LB D sb) q := by
  have p0 : ∀ w, 0 ≤ xl (gb sb) (ga sa) (off D sb sa) w := fun w => su_nonneg fun _ => bi_nonneg _
  refine eighth hL (su_nonneg fun w => Int.mul_nonneg (bi_nonneg _) (p0 w)) (by omega) (rg_nonneg q) ?_
  refine (ord_b h.rb).rev.before _ p0 (by omega) (by omega) (by omega : (4 : Int) ≤ b) (fun w g => h.left_b w g) (Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun w => su_le fun t => bi_le fun r => ?_) (by omega)) h.total') q (h.sb_L q)
  exact (Bool.and_eq_true_iff.1 r).2
theorem Near.total_a (h : Near L a b D sb sa) : (L : Int) * (su fun s => su fun v => bi (!Nat.beq (off D sb sa v s) 0)) ≤ b * a := by
  rw [su_comm fun s v => bi (!Nat.beq (off D sb sa v s) 0), Int.mul_comm (b : Int)]; exact h.total'
theorem Near.yr_le (h : Near L a b D sb sa) (hL : 1000 ≤ L) (ha : 100 ≤ a) (p : Fin (3 * a)) :
    8 * (su fun t => bi (LA D sa t p) * yr (gb sb) (ga sa) (off D sb sa) t) ≤ b * lf (LA D sa) p := by
  have p0 : ∀ w, 0 ≤ yr (gb sb) (ga sa) (off D sb sa) w := fun w => su_nonneg fun _ => bi_nonneg _
  refine eighth hL (su_nonneg fun w => Int.mul_nonneg (bi_nonneg _) (p0 w)) (by omega) (lf_nonneg p) ?_
  refine (ord_a h.ra).before _ p0 (by omega) (by omega) (by omega : (4 : Int) ≤ a) (fun w g => h.right_a w g) (Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun w => su_le fun t => bi_le fun r => ?_) (by omega)) h.total_a) p (h.sa_L p)
  exact (Bool.and_eq_true_iff.1 r).2
theorem Near.yl_le (h : Near L a b D sb sa) (hL : 1000 ≤ L) (ha : 100 ≤ a) (p : Fin (3 * a)) :
    8 * (su fun t => bi (LA D sa p t) * yl (gb sb) (ga sa) (off D sb sa) t) ≤ b * rg (LA D sa) p := by
  have p0 : ∀ w, 0 ≤ yl (gb sb) (ga sa) (off D sb sa) w := fun w => su_nonneg fun _ => bi_nonneg _
  refine eighth hL (su_nonneg fun w => Int.mul_nonneg (bi_nonneg _) (p0 w)) (by omega) (rg_nonneg p) ?_
  refine (ord_a h.ra).rev.before _ p0 (by omega) (by omega) (by omega : (4 : Int) ≤ a) (fun w g => h.left_a w g) (Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun w => su_le fun t => bi_le fun r => ?_) (by omega)) h.total_a) p (h.sa_L p)
  exact (Bool.and_eq_true_iff.1 r).2

/-! ## One wrong edge between opposite groups -/
theorem ol_iff {n m : Nat} {J : Fin n → Nat} {I : Fin m → Nat} {f : Fin n → Fin m → Nat} {q : Fin n} {p : Fin m} (h : OL J I f q p = true) : I p = pl (J q) 1 := beq_iff.1 (Bool.and_eq_true_iff.1 h).1
theorem or_iff {n m : Nat} {J : Fin n → Nat} {I : Fin m → Nat} {f : Fin n → Fin m → Nat} {q : Fin n} {p : Fin m} (h : OR J I f q p = true) : I p = pl (J q) 1 := beq_iff.1 (Bool.and_eq_true_iff.1 h).1
theorem opp_rev {i j : Nat} (hj : j < 3) (h : i = pl j 1) : j = pl i 2 := by
  have h : i = (j + 1) % 3 := h
  show j = (i + 2) % 3; omega

/-- the loss because of groups of different sizes -/
def loss (a b : Nat) (sb : Fin (3 * b) → Nat) (sa : Fin (3 * a) → Nat) : Int := 33 * (a * eta b sb + b * xi a sa)
theorem Near.edge_L (h : Near L a b D sb sa) (hL : 1000 ≤ L) (ha : 100 ≤ a) (hb : 100 ≤ b) (q : Fin (3 * b)) (p : Fin (3 * a)) :
    a * (lf (LB D sb) q + 1) + b * (lf (LA D sa) p + 1) - loss a b sb sa ≤
      4 * HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) q p - 3 * rg (LB D sb) q * (2 * lf (LA D sa) p + 1) - 3 * rg (LA D sa) p * (2 * lf (LB D sb) q + 1)
        - 4 * rg (LB D sb) q * pos (-ex a sa (pl (gb sb q) 1)) - 4 * rg (LA D sa) p * pos (-hx b sb (pl (ga sa p) 2)) := by
  have jq := gb_lt sb q
  have ip := h.ga_lt p
  have x := h.xi_small hL
  have y := h.eta_small hL
  have s1 := (ord_b (D := D) h.rb).size q
  have s2 := (ord_a (D := D) h.ra).size p
  have e1 := h.ex_le (i := ga sa p) ip
  have e2 := h.ex_le (i := pl (gb sb q) 2) (pl_lt _ _)
  have e3 := h.ex_le (i := gb sb q) jq
  have h1 := hx_le (b := b) (sb := sb) (j := gb sb q) jq
  have h2 := hx_le (b := b) (sb := sb) (j := pl (gb sb q) 1) (pl_lt _ _)
  have h3 := hx_le (b := b) (sb := sb) (j := pl (ga sa p) 1) (pl_lt _ _)
  have u := h.ex_le (i := pl (gb sb q) 1) (pl_lt _ _)
  have v := hx_le (b := b) (sb := sb) (j := pl (ga sa p) 2) (pl_lt _ _)
  have key := edge_ineq (a := a) (b := b) (l := lf (LB D sb) q) (r := rg (LB D sb) q) (l' := lf (LA D sa) p) (r' := rg (LA D sa) p) (by omega) (by omega) (lf_nonneg q) (rg_nonneg q) (lf_nonneg p) (rg_nonneg p)
    (show _ = (b : Int) + (gs (gb sb) (gb sb q) - b) by omega) (show _ = (a : Int) + (gs (ga sa) (ga sa p) - a) by omega) (h.xr_le hL hb q) (h.yr_le hL ha p) (by omega : xi a sa ≤ a) (by omega : eta b sb ≤ b)
    e1 e2 e3 h1 h2 h3 (pos_le (by omega : -ex a sa (pl (gb sb q) 1) ≤ xi a sa) x.1) (pos_le (by omega : -hx b sb (pl (ga sa p) 2) ≤ eta b sb) y.1)
  unfold ex hx at key
  simp only [add_sub_self] at key
  exact key
theorem Near.edge_R (h : Near L a b D sb sa) (hL : 1000 ≤ L) (ha : 100 ≤ a) (hb : 100 ≤ b) (q : Fin (3 * b)) (p : Fin (3 * a)) :
    a * (rg (LB D sb) q + 1) + b * (rg (LA D sa) p + 1) - loss a b sb sa ≤
      4 * HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) q p - 3 * lf (LB D sb) q * (2 * rg (LA D sa) p + 1) - 3 * lf (LA D sa) p * (2 * rg (LB D sb) q + 1)
        - 4 * lf (LB D sb) q * pos (-ex a sa (pl (gb sb q) 1)) - 4 * lf (LA D sa) p * pos (-hx b sb (pl (ga sa p) 2)) := by
  have jq := gb_lt sb q
  have ip := h.ga_lt p
  have x := h.xi_small hL
  have y := h.eta_small hL
  have s1 := (ord_b (D := D) h.rb).size q
  have s2 := (ord_a (D := D) h.ra).size p
  have e1 := h.ex_le (i := ga sa p) ip
  have e2 := h.ex_le (i := pl (gb sb q) 2) (pl_lt _ _)
  have e3 := h.ex_le (i := gb sb q) jq
  have h1 := hx_le (b := b) (sb := sb) (j := gb sb q) jq
  have h2 := hx_le (b := b) (sb := sb) (j := pl (gb sb q) 2) (pl_lt _ _)
  have h3 := hx_le (b := b) (sb := sb) (j := ga sa p) ip
  have u := h.ex_le (i := pl (gb sb q) 1) (pl_lt _ _)
  have v := hx_le (b := b) (sb := sb) (j := pl (ga sa p) 2) (pl_lt _ _)
  have key := edge_ineq (a := a) (b := b) (l := rg (LB D sb) q) (r := lf (LB D sb) q) (l' := rg (LA D sa) p) (r' := lf (LA D sa) p) (by omega) (by omega) (rg_nonneg q) (lf_nonneg q) (rg_nonneg p) (lf_nonneg p)
    (show _ = (b : Int) + (gs (gb sb) (gb sb q) - b) by omega) (show _ = (a : Int) + (gs (ga sa) (ga sa p) - a) by omega) (h.xl_le hL hb q) (h.yl_le hL ha p) (by omega : xi a sa ≤ a) (by omega : eta b sb ≤ b)
    e1 e3 e2 h1 h2 h3 (pos_le (by omega : -ex a sa (pl (gb sb q) 1) ≤ xi a sa) x.1) (pos_le (by omega : -hx b sb (pl (ga sa p) 2) ≤ eta b sb) y.1)
  unfold ex hx at key
  simp only [add_sub_self] at key
  exact key

/-- the squares in the words of the pairs of one group -/
def DB (D : BookDrawing (3 * a) (3 * b) 3) (sb : Fin (3 * b) → Nat) (sa : Fin (3 * a) → Nat) : Int :=
  su fun v => su fun w => bi (LB D sb v w) * (3 * ((ex a sa (pl (gb sb v) 1) + rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w) *
    (ex a sa (pl (gb sb v) 1) + rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w)))
def DA (D : BookDrawing (3 * a) (3 * b) 3) (sb : Fin (3 * b) → Nat) (sa : Fin (3 * a) → Nat) : Int :=
  su fun s => su fun t => bi (LA D sa s t) * (3 * ((hx b sb (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t) *
    (hx b sb (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t)))

theorem Near.combine (h : Near L a b D sb sa) (hL : 1000 ≤ L) (ha : 100 ≤ a) (hb : 100 ≤ b) :
    (su fun v => su fun w => bi (LB D sb v w) * (3 * (pos (ex a sa (pl (gb sb v) 1)) * pos (ex a sa (pl (gb sb v) 1))))) +
      (su fun s => su fun t => bi (LA D sa s t) * (3 * (pos (hx b sb (pl (ga sa s) 2)) * pos (hx b sb (pl (ga sa s) 2))))) +
      (su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * (a * (lf (LB D sb) q + 1) + b * (lf (LA D sa) p + 1) - loss a b sb sa)) +
      (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * (a * (rg (LB D sb) q + 1) + b * (rg (LA D sa) p + 1) - loss a b sb sa)) ≤
      DB D sb sa + DA D sb sa + 4 * Q4 (NQ D sb sa) := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have t1 := type_bound (OL (gb sb) (ga sa) (off D sb sa)) ob oa (fun i => pl i 2) (fun j => pl j 1) (fun q p r => ol_iff r) (fun q p r => opp_rev (gb_lt sb q) (ol_iff r)) (HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa))
    (fun q p => a * (lf (LB D sb) q + 1) + b * (lf (LA D sa) p + 1) - loss a b sb sa) (fun q => pos (-ex a sa (pl (gb sb q) 1))) (fun p => pos (-hx b sb (pl (ga sa p) 2))) fun q p _ => h.edge_L hL ha hb q p
  have t2 := type_bound (OR (gb sb) (ga sa) (off D sb sa)) ob.rev oa.rev (fun i => pl i 2) (fun j => pl j 1) (fun q p r => or_iff r) (fun q p r => opp_rev (gb_lt sb q) (or_iff r)) (HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa))
    (fun q p => a * (rg (LB D sb) q + 1) + b * (rg (LA D sa) p + 1) - loss a b sb sa) (fun q => pos (-ex a sa (pl (gb sb q) 1))) (fun p => pos (-hx b sb (pl (ga sa p) 2))) fun q p _ => h.edge_R hL ha hb q p
  have s1 := type_split (Rb := LB D sb) (Ra := LA D sa) (OL (gb sb) (ga sa) (off D sb sa)) (HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (lam (gb sb) (ga sa) (off D sb sa)) (sig (gb sb) (ga sa) (off D sb sa))
  have s2 := type_split (Rb := fun x y => LB D sb y x) (Ra := fun x y => LA D sa y x) (OR (gb sb) (ga sa) (off D sb sa)) (HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (rho (gb sb) (ga sa) (off D sb sa)) (mu (gb sb) (ga sa) (off D sb sa))
  have p1 := pair_sum (R := LB D sb) (fun v => ex a sa (pl (gb sb v) 1)) (rho (gb sb) (ga sa) (off D sb sa)) (lam (gb sb) (ga sa) (off D sb sa)) (eb (OL (gb sb) (ga sa) (off D sb sa))) (eb (OR (gb sb) (ga sa) (off D sb sa)))
    (fun v w r => by rw [ob.grp v w r]) (fun _ => su_nonneg fun _ => bi_nonneg _) (fun _ => su_nonneg fun _ => bi_nonneg _) (eb_nonneg _) (eb_nonneg _)
  have p2 := pair_sum (R := LA D sa) (fun s => hx b sb (pl (ga sa s) 2)) (mu (gb sb) (ga sa) (off D sb sa)) (sig (gb sb) (ga sa) (off D sb sa)) (ea (OL (gb sb) (ga sa) (off D sb sa))) (ea (OR (gb sb) (ga sa) (off D sb sa)))
    (fun v w r => by rw [oa.grp v w r]) (fun _ => su_nonneg fun _ => bi_nonneg _) (fun _ => su_nonneg fun _ => bi_nonneg _) (ea_nonneg _) (ea_nonneg _)
  have z := terms_sum (IV D sb sa) ob oa (gb_lt sb) h.ga_lt (off_lt D sb sa) fun q p r => h.swap hL ha hb q p r
  rw [s1] at z
  have z := (congrArg (· ≤ _) (congrArg (_ + ·) s2)).mp z
  unfold DB DA
  have e : Q4 (NQ D sb sa) = Q4 fun v w s t => ne v w * (ne s t * PS (IV D sb sa) (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) v s w t) := rfl
  rw [← e] at z
  have t2 : _ ≤ 4 * (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) q p) -
      (su fun q => lf (LB D sb) q * (3 * (eb (OR (gb sb) (ga sa) (off D sb sa)) q * eb (OR (gb sb) (ga sa) (off D sb sa)) q) + 4 * (eb (OR (gb sb) (ga sa) (off D sb sa)) q * pos (-ex a sa (pl (gb sb q) 1))))) -
      su fun p => lf (LA D sa) p * (3 * (ea (OR (gb sb) (ga sa) (off D sb sa)) p * ea (OR (gb sb) (ga sa) (off D sb sa)) p) + 4 * (ea (OR (gb sb) (ga sa) (off D sb sa)) p * pos (-hx b sb (pl (ga sa p) 2)))) := t2
  omega
end
end BookCrossing.Stable
