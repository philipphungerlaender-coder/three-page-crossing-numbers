import BookCrossing.Any.Wrong
import BookCrossing.Any.Pair
/-!
# Wrong edges between opposite groups, for all `m` and `n`
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- size of a group minus `b` -/
def dev {n : Nat} (J : Fin n → Nat) (b j : Nat) : Int := gs J j - b
/-- the sum of the positive parts -/
def excess {n : Nat} (J : Fin n → Nat) (b : Nat) : Int := pos (dev J b 0) + pos (dev J b 1) + pos (dev J b 2)
theorem dev_sum {n : Nat} {J : Fin n → Nat} (hJ : ∀ w, J w < 3) (b : Nat) : dev J b 0 + dev J b 1 + dev J b 2 = n - 3 * b := by
  have := size_sum hJ; unfold dev; omega
theorem excess_nonneg {n : Nat} (J : Fin n → Nat) (b : Nat) : 0 ≤ excess J b := by
  have h1 := pos_nonneg (dev J b 0)
  have h2 := pos_nonneg (dev J b 1)
  have h3 := pos_nonneg (dev J b 2)
  unfold excess; omega
theorem dev_le {n : Nat} {J : Fin n → Nat} (hJ : ∀ w, J w < 3) {b : Nat} (_ : n ≤ 3 * b) {j : Nat} (hj : j < 3) : -(excess J b + (3 * b - n)) ≤ dev J b j ∧ dev J b j ≤ excess J b := by
  have s := dev_sum hJ b
  have h1 := pos_nonneg (dev J b 0)
  have h2 := pos_nonneg (dev J b 1)
  have h3 := pos_nonneg (dev J b 2)
  have k1 := le_pos (dev J b 0)
  have k2 := le_pos (dev J b 1)
  have k3 := le_pos (dev J b 2)
  unfold excess
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega
theorem excess_small {n : Nat} {J : Fin n → Nat} {b : Nat} (h : ∀ j, j < 3 → 1000 * gs J j ≤ 1001 * b) : 100 * excess J b ≤ b := by
  have f : ∀ i, 1000 * gs J i ≤ 1001 * b → 1000 * pos (dev J b i) ≤ b := by
    intro i r; unfold pos dev; split <;> omega
  have f0 := f 0 (h 0 (by decide))
  have f1 := f 1 (h 1 (by decide))
  have f2 := f 2 (h 2 (by decide))
  unfold excess; omega

/-! ## Wrong edges to the neighbours of the vertices on one side -/
theorem hundredth {L : Nat} (hL : 1000 ≤ L) {X A l : Int} (hX : 0 ≤ X) (hA : 0 ≤ A) (hl : 0 ≤ l) (h : (L : Int) * X ≤ 2 * A * l) : 100 * X ≤ A * l := by
  have h1 : 1000 * X ≤ L * X := Int.mul_le_mul_of_nonneg_right (by omega) hX
  have h2 := Int.mul_nonneg hA hl
  have h3 : 2 * A * l = 2 * (A * l) := Int.mul_assoc _ _ _
  omega

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
theorem NearAny.sb_L (h : NearAny L a b D sb sa) (q : Fin n) : (L : Int) * b ≤ L * gs (gb sb) (gb sb q) + b := by
  have := (h.sizeb _ (gb_lt sb q)).2
  rw [← gs_count]; exact_mod_cast this
theorem NearAny.sa_L (h : NearAny L a b D sb sa) (p : Fin m) : (L : Int) * a ≤ L * gs (ga sa) (ga sa p) + a := by
  have := (h.sizea _ (h.ga_lt p)).2
  rw [← gs_count]; exact_mod_cast this
theorem NearAny.xr_le (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (hb : 100 ≤ b) (q : Fin n) :
    100 * (su fun w => bi (LB D sb w q) * xr (gb sb) (ga sa) (off D sb sa) w) ≤ a * lf (LB D sb) q := by
  have p0 : ∀ w, 0 ≤ xr (gb sb) (ga sa) (off D sb sa) w := fun w => su_nonneg fun _ => bi_nonneg _
  refine hundredth hL (su_nonneg fun w => Int.mul_nonneg (bi_nonneg _) (p0 w)) (by omega) (lf_nonneg q) ?_
  refine (ord_b h.rb).before _ p0 (by omega) (by omega) (by omega : (4 : Int) ≤ b) (fun w g => h.right_b w g) (Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun w => su_le fun t => bi_le fun r => ?_) (by omega)) h.total') q (h.sb_L q)
  exact (Bool.and_eq_true_iff.1 r).2
theorem NearAny.xl_le (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (hb : 100 ≤ b) (q : Fin n) :
    100 * (su fun w => bi (LB D sb q w) * xl (gb sb) (ga sa) (off D sb sa) w) ≤ a * rg (LB D sb) q := by
  have p0 : ∀ w, 0 ≤ xl (gb sb) (ga sa) (off D sb sa) w := fun w => su_nonneg fun _ => bi_nonneg _
  refine hundredth hL (su_nonneg fun w => Int.mul_nonneg (bi_nonneg _) (p0 w)) (by omega) (rg_nonneg q) ?_
  refine (ord_b h.rb).rev.before _ p0 (by omega) (by omega) (by omega : (4 : Int) ≤ b) (fun w g => h.left_b w g) (Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun w => su_le fun t => bi_le fun r => ?_) (by omega)) h.total') q (h.sb_L q)
  exact (Bool.and_eq_true_iff.1 r).2
theorem NearAny.total_a (h : NearAny L a b D sb sa) : (L : Int) * (su fun s => su fun v => bi (!Nat.beq (off D sb sa v s) 0)) ≤ b * a := by
  rw [su_comm fun s v => bi (!Nat.beq (off D sb sa v s) 0), Int.mul_comm (b : Int)]; exact h.total'
theorem NearAny.yr_le (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (ha : 100 ≤ a) (p : Fin m) :
    100 * (su fun t => bi (LA D sa t p) * yr (gb sb) (ga sa) (off D sb sa) t) ≤ b * lf (LA D sa) p := by
  have p0 : ∀ w, 0 ≤ yr (gb sb) (ga sa) (off D sb sa) w := fun w => su_nonneg fun _ => bi_nonneg _
  refine hundredth hL (su_nonneg fun w => Int.mul_nonneg (bi_nonneg _) (p0 w)) (by omega) (lf_nonneg p) ?_
  refine (ord_a h.ra).before _ p0 (by omega) (by omega) (by omega : (4 : Int) ≤ a) (fun w g => h.right_a w g) (Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun w => su_le fun t => bi_le fun r => ?_) (by omega)) h.total_a) p (h.sa_L p)
  exact (Bool.and_eq_true_iff.1 r).2
theorem NearAny.yl_le (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (ha : 100 ≤ a) (p : Fin m) :
    100 * (su fun t => bi (LA D sa p t) * yl (gb sb) (ga sa) (off D sb sa) t) ≤ b * rg (LA D sa) p := by
  have p0 : ∀ w, 0 ≤ yl (gb sb) (ga sa) (off D sb sa) w := fun w => su_nonneg fun _ => bi_nonneg _
  refine hundredth hL (su_nonneg fun w => Int.mul_nonneg (bi_nonneg _) (p0 w)) (by omega) (rg_nonneg p) ?_
  refine (ord_a h.ra).rev.before _ p0 (by omega) (by omega) (by omega : (4 : Int) ≤ a) (fun w g => h.left_a w g) (Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun w => su_le fun t => bi_le fun r => ?_) (by omega)) h.total_a) p (h.sa_L p)
  exact (Bool.and_eq_true_iff.1 r).2

/-! ## One wrong edge between opposite groups -/
/-- the loss because of groups of different sizes -/
def lossAny {m n : Nat} (a b : Nat) (sb : Fin n → Nat) (sa : Fin m → Nat) : Int := 33 * (a * excess (gb sb) b + b * excess (ga sa) a) + 9 * ((a : Int) * (3 * b - n) + b * (3 * a - m))
theorem NearAny.up_a (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) : 0 ≤ excess (ga sa) a ∧ 100 * excess (ga sa) a ≤ a := ⟨excess_nonneg _ _, excess_small fun _ hj => (h.sa_int hL hj).2⟩
theorem NearAny.up_b (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) : 0 ≤ excess (gb sb) b ∧ 100 * excess (gb sb) b ≤ b := ⟨excess_nonneg _ _, excess_small fun _ hj => (h.sb_int hL hj).2⟩
theorem NearAny.edge_L (h : NearAny L a b D sb sa) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (hL : 1000 ≤ L) (ha : 1000 ≤ a) (hb : 1000 ≤ b) (q : Fin n) (p : Fin m) :
    a * (lf (LB D sb) q + 1) + b * (lf (LA D sa) p + 1) - lossAny a b sb sa ≤
      4 * HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) q p - 3 * rg (LB D sb) q * (2 * lf (LA D sa) p + 1) - 3 * rg (LA D sa) p * (2 * lf (LB D sb) q + 1)
        - 4 * rg (LB D sb) q * pos (-dev (ga sa) a (pl (gb sb q) 1)) - 4 * rg (LA D sa) p * pos (-dev (gb sb) b (pl (ga sa p) 2)) := by
  have jq := gb_lt sb q
  have ip := h.ga_lt p
  have x := h.up_a hL
  have y := h.up_b hL
  have s1 := (ord_b (D := D) h.rb).size q
  have s2 := (ord_a (D := D) h.ra).size p
  have e1 := dev_le (j := ga sa p) h.ga_lt hm ip
  have e2 := dev_le (j := pl (gb sb q) 2) h.ga_lt hm (pl_lt _ _)
  have e3 := dev_le (j := gb sb q) h.ga_lt hm jq
  have h1 := dev_le (j := gb sb q) (gb_lt sb) hn jq
  have h2 := dev_le (j := pl (gb sb q) 1) (gb_lt sb) hn (pl_lt _ _)
  have h3 := dev_le (j := pl (ga sa p) 1) (gb_lt sb) hn (pl_lt _ _)
  have u := dev_le (j := pl (gb sb q) 1) h.ga_lt hm (pl_lt _ _)
  have v := dev_le (j := pl (ga sa p) 2) (gb_lt sb) hn (pl_lt _ _)
  have key := edge_ineq_any (a := a) (b := b) (x := excess (ga sa) a) (y := excess (gb sb) b) (d := 3 * a - m) (d' := 3 * b - n) (l := lf (LB D sb) q) (r := rg (LB D sb) q) (l' := lf (LA D sa) p) (r' := rg (LA D sa) p) (by omega) (by omega) (lf_nonneg q) (rg_nonneg q) (lf_nonneg p) (rg_nonneg p)
    (show _ = (b : Int) + (gs (gb sb) (gb sb q) - b) by omega) (show _ = (a : Int) + (gs (ga sa) (ga sa p) - a) by omega) (h.xr_le hL (by omega) q) (h.yr_le hL (by omega) p) x.1 y.1 x.2 y.2 (by omega) (by omega)
    e1 e2 e3 h1 h2 h3 (pos_le (by omega : -dev (ga sa) a (pl (gb sb q) 1) ≤ excess (ga sa) a + (3 * a - m)) (by omega)) (pos_le (by omega : -dev (gb sb) b (pl (ga sa p) 2) ≤ excess (gb sb) b + (3 * b - n)) (by omega))
  unfold dev at key
  simp only [add_sub_self] at key
  exact key
theorem NearAny.edge_R (h : NearAny L a b D sb sa) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (hL : 1000 ≤ L) (ha : 1000 ≤ a) (hb : 1000 ≤ b) (q : Fin n) (p : Fin m) :
    a * (rg (LB D sb) q + 1) + b * (rg (LA D sa) p + 1) - lossAny a b sb sa ≤
      4 * HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) q p - 3 * lf (LB D sb) q * (2 * rg (LA D sa) p + 1) - 3 * lf (LA D sa) p * (2 * rg (LB D sb) q + 1)
        - 4 * lf (LB D sb) q * pos (-dev (ga sa) a (pl (gb sb q) 1)) - 4 * lf (LA D sa) p * pos (-dev (gb sb) b (pl (ga sa p) 2)) := by
  have jq := gb_lt sb q
  have ip := h.ga_lt p
  have x := h.up_a hL
  have y := h.up_b hL
  have s1 := (ord_b (D := D) h.rb).size q
  have s2 := (ord_a (D := D) h.ra).size p
  have e1 := dev_le (j := ga sa p) h.ga_lt hm ip
  have e2 := dev_le (j := pl (gb sb q) 2) h.ga_lt hm (pl_lt _ _)
  have e3 := dev_le (j := gb sb q) h.ga_lt hm jq
  have h1 := dev_le (j := gb sb q) (gb_lt sb) hn jq
  have h2 := dev_le (j := pl (gb sb q) 2) (gb_lt sb) hn (pl_lt _ _)
  have h3 := dev_le (j := ga sa p) (gb_lt sb) hn ip
  have u := dev_le (j := pl (gb sb q) 1) h.ga_lt hm (pl_lt _ _)
  have v := dev_le (j := pl (ga sa p) 2) (gb_lt sb) hn (pl_lt _ _)
  have key := edge_ineq_any (a := a) (b := b) (x := excess (ga sa) a) (y := excess (gb sb) b) (d := 3 * a - m) (d' := 3 * b - n) (l := rg (LB D sb) q) (r := lf (LB D sb) q) (l' := rg (LA D sa) p) (r' := lf (LA D sa) p) (by omega) (by omega) (rg_nonneg q) (lf_nonneg q) (rg_nonneg p) (lf_nonneg p)
    (show _ = (b : Int) + (gs (gb sb) (gb sb q) - b) by omega) (show _ = (a : Int) + (gs (ga sa) (ga sa p) - a) by omega) (h.xl_le hL (by omega) q) (h.yl_le hL (by omega) p) x.1 y.1 x.2 y.2 (by omega) (by omega)
    e1 e3 e2 h1 h2 h3 (pos_le (by omega : -dev (ga sa) a (pl (gb sb q) 1) ≤ excess (ga sa) a + (3 * a - m)) (by omega)) (pos_le (by omega : -dev (gb sb) b (pl (ga sa p) 2) ≤ excess (gb sb) b + (3 * b - n)) (by omega))
  unfold dev at key
  simp only [add_sub_self] at key
  exact key

/-- the squares in the words of the pairs of one group, only the positive deviations -/
def PB (a : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Int :=
  su fun v => su fun w => bi (LB D sb v w) * (3 * (pos (dev (ga sa) a (pl (gb sb v) 1) + rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w) *
    pos (dev (ga sa) a (pl (gb sb v) 1) + rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w)))
def PA (b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Int :=
  su fun s => su fun t => bi (LA D sa s t) * (3 * (pos (dev (gb sb) b (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t) *
    pos (dev (gb sb) b (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t)))

theorem NearAny.combine (h : NearAny L a b D sb sa) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (hL : 1000 ≤ L) (ha : 1000 ≤ a) (hb : 1000 ≤ b) :
    (su fun v => su fun w => bi (LB D sb v w) * (3 * (pos (dev (ga sa) a (pl (gb sb v) 1)) * pos (dev (ga sa) a (pl (gb sb v) 1))))) +
      (su fun s => su fun t => bi (LA D sa s t) * (3 * (pos (dev (gb sb) b (pl (ga sa s) 2)) * pos (dev (gb sb) b (pl (ga sa s) 2))))) +
      (su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * (a * (lf (LB D sb) q + 1) + b * (lf (LA D sa) p + 1) - lossAny a b sb sa)) +
      (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * (a * (rg (LB D sb) q + 1) + b * (rg (LA D sa) p + 1) - lossAny a b sb sa)) ≤
      PB a D sb sa + PA b D sb sa + 4 * Q4 (NQ D sb sa) := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have t1 := type_bound (OL (gb sb) (ga sa) (off D sb sa)) ob oa (fun i => pl i 2) (fun j => pl j 1) (fun q p r => ol_iff r) (fun q p r => opp_rev (gb_lt sb q) (ol_iff r)) (HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa))
    (fun q p => a * (lf (LB D sb) q + 1) + b * (lf (LA D sa) p + 1) - lossAny a b sb sa) (fun q => pos (-dev (ga sa) a (pl (gb sb q) 1))) (fun p => pos (-dev (gb sb) b (pl (ga sa p) 2))) fun q p _ => h.edge_L hm hn hm2 hn2 hL ha hb q p
  have t2 := type_bound (OR (gb sb) (ga sa) (off D sb sa)) ob.rev oa.rev (fun i => pl i 2) (fun j => pl j 1) (fun q p r => or_iff r) (fun q p r => opp_rev (gb_lt sb q) (or_iff r)) (HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa))
    (fun q p => a * (rg (LB D sb) q + 1) + b * (rg (LA D sa) p + 1) - lossAny a b sb sa) (fun q => pos (-dev (ga sa) a (pl (gb sb q) 1))) (fun p => pos (-dev (gb sb) b (pl (ga sa p) 2))) fun q p _ => h.edge_R hm hn hm2 hn2 hL ha hb q p
  have s1 := type_split (Rb := LB D sb) (Ra := LA D sa) (OL (gb sb) (ga sa) (off D sb sa)) (HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (lam (gb sb) (ga sa) (off D sb sa)) (sig (gb sb) (ga sa) (off D sb sa))
  have s2 := type_split (Rb := fun x y => LB D sb y x) (Ra := fun x y => LA D sa y x) (OR (gb sb) (ga sa) (off D sb sa)) (HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (rho (gb sb) (ga sa) (off D sb sa)) (mu (gb sb) (ga sa) (off D sb sa))
  have p1 := pair_sum_any (R := LB D sb) (fun v => dev (ga sa) a (pl (gb sb v) 1)) (rho (gb sb) (ga sa) (off D sb sa)) (lam (gb sb) (ga sa) (off D sb sa)) (eb (OL (gb sb) (ga sa) (off D sb sa))) (eb (OR (gb sb) (ga sa) (off D sb sa)))
    (fun v w r => by rw [ob.grp v w r]) (fun _ => su_nonneg fun _ => bi_nonneg _) (fun _ => su_nonneg fun _ => bi_nonneg _) (eb_nonneg _) (eb_nonneg _)
  have p2 := pair_sum_any (R := LA D sa) (fun s => dev (gb sb) b (pl (ga sa s) 2)) (mu (gb sb) (ga sa) (off D sb sa)) (sig (gb sb) (ga sa) (off D sb sa)) (ea (OL (gb sb) (ga sa) (off D sb sa))) (ea (OR (gb sb) (ga sa) (off D sb sa)))
    (fun v w r => by rw [oa.grp v w r]) (fun _ => su_nonneg fun _ => bi_nonneg _) (fun _ => su_nonneg fun _ => bi_nonneg _) (ea_nonneg _) (ea_nonneg _)
  have z := terms_sum (IV D sb sa) ob oa (gb_lt sb) h.ga_lt (off_lt D sb sa) fun q p r => h.swap hm hn hL (by omega) (by omega) q p r
  rw [s1] at z
  have z := (congrArg (· ≤ _) (congrArg (_ + ·) s2)).mp z
  unfold PB PA
  have e : Q4 (NQ D sb sa) = Q4 fun v w s t => ne v w * (ne s t * PS (IV D sb sa) (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) v s w t) := rfl
  rw [← e] at z
  have t2 : _ ≤ 4 * (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) q p) -
      (su fun q => lf (LB D sb) q * (3 * (eb (OR (gb sb) (ga sa) (off D sb sa)) q * eb (OR (gb sb) (ga sa) (off D sb sa)) q) + 4 * (eb (OR (gb sb) (ga sa) (off D sb sa)) q * pos (-dev (ga sa) a (pl (gb sb q) 1))))) -
      su fun p => lf (LA D sa) p * (3 * (ea (OR (gb sb) (ga sa) (off D sb sa)) p * ea (OR (gb sb) (ga sa) (off D sb sa)) p) + 4 * (ea (OR (gb sb) (ga sa) (off D sb sa)) p * pos (-dev (gb sb) b (pl (ga sa p) 2)))) := t2
  omega
end
end BookCrossing.Stable
