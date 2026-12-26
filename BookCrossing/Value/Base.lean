import BookCrossing.Value.Pairs
/-!
# The lower bound in terms of the values of the wrong edges
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- the slack covers at most `t` for every pair -/
theorem cap_sum {n : Nat} {R : Fin n → Fin n → Bool} (E y t : Fin n → Int) (hE : ∀ q, 0 ≤ E q) (ht : ∀ v w, R v w = true → t v = t w) :
    (su fun q => E q * su fun w => bi (R q w) * (y w - pos (y w - t w))) ≤ su fun q => E q * (rg R q * t q) := by
  refine su_le fun q => Int.mul_le_mul_of_nonneg_left ?_ (hE q)
  unfold rg
  rw [← su_smul']
  refine su_le fun w => bi_mul_le fun r => ?_
  have := le_pos (y w - t w)
  rw [ht q w r]; omega

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- the values of all wrong edges of one type -/
def valL (a b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Int := su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * edgeL a b D sb sa q p
def valR (a b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Int := su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * edgeR a b D sb sa q p
theorem tb_grp (ob : Ord (gb sb) (LB D sb)) (a : Nat) (v w : Fin n) (r : LB D sb v w = true) : tb sb sa a v = tb sb sa a w := by unfold tb; rw [ob.grp v w r]
theorem ta_grp (oa : Ord (ga sa) (LA D sa)) (b : Nat) (s t : Fin m) (r : LA D sa s t = true) : ta sb sa b s = ta sb sa b t := by unfold ta; rw [oa.grp s t r]

theorem split_val (O : Fin n → Fin m → Bool) (H : Fin n → Fin m → Int) (Z : Fin n → Int) (Z' : Fin m → Int) :
    (su fun q => su fun p => bi (O q p) * (H q p - Z q - Z' p)) = (su fun q => su fun p => bi (O q p) * H q p) - (su fun q => eb O q * Z q) - su fun p => ea O p * Z' p := by
  have e1 : (su fun q => eb O q * Z q) = su fun q => su fun p => bi (O q p) * Z q := su_congr fun q => (su_smul' _ _).symm
  have e2 : (su fun p => ea O p * Z' p) = su fun q => su fun p => bi (O q p) * Z' p := by
    rw [su_comm fun q p => bi (O q p) * Z' p]; exact su_congr fun p => (su_smul' _ _).symm
  rw [e1, e2, ← su_sub, ← su_sub]
  refine su_congr fun q => ?_
  rw [← su_sub, ← su_sub]
  exact su_congr fun p => by rw [Int.mul_sub, Int.mul_sub]

theorem valL_le (ob : Ord (gb sb) (LB D sb)) (oa : Ord (ga sa) (LA D sa)) (a b : Nat) : valL a b D sb sa ≤ sumL D sb sa - capBL D sb sa a - capAL D sb sa b := by
  have c1 := cap_sum (R := LB D sb) (eb (OL (gb sb) (ga sa) (off D sb sa))) (lam (gb sb) (ga sa) (off D sb sa)) (tb sb sa a) (eb_nonneg _) (tb_grp ob a)
  have c2 := cap_sum (R := LA D sa) (ea (OL (gb sb) (ga sa) (off D sb sa))) (sig (gb sb) (ga sa) (off D sb sa)) (ta sb sa b) (ea_nonneg _) (ta_grp oa b)
  have e := split_val (OL (gb sb) (ga sa) (off D sb sa)) (HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (fun q => rg (LB D sb) q * tb sb sa a q) (fun p => rg (LA D sa) p * ta sb sa b p)
  unfold valL edgeL sumL capBL capAL
  rw [e]; omega
theorem valR_le (ob : Ord (gb sb) (LB D sb)) (oa : Ord (ga sa) (LA D sa)) (a b : Nat) : valR a b D sb sa ≤ sumR D sb sa - capBR D sb sa a - capAR D sb sa b := by
  have c1 := cap_sum (R := fun x y => LB D sb y x) (eb (OR (gb sb) (ga sa) (off D sb sa))) (rho (gb sb) (ga sa) (off D sb sa)) (tb sb sa a) (eb_nonneg _) fun v w r => (tb_grp ob a w v r).symm
  have c2 := cap_sum (R := fun x y => LA D sa y x) (ea (OR (gb sb) (ga sa) (off D sb sa))) (mu (gb sb) (ga sa) (off D sb sa)) (ta sb sa b) (ea_nonneg _) fun v w r => (ta_grp oa b w v r).symm
  have e := split_val (OR (gb sb) (ga sa) (off D sb sa)) (HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (fun q => lf (LB D sb) q * tb sb sa a q) (fun p => lf (LA D sa) p * ta sb sa b p)
  have r1 : ∀ q, rg (fun x y => LB D sb y x) q = lf (LB D sb) q := fun _ => rfl
  have r2 : ∀ p, rg (fun x y => LA D sa y x) p = lf (LA D sa) p := fun _ => rfl
  simp only [r1] at c1
  simp only [r2] at c2
  unfold valR edgeR sumR capBR capAR
  rw [e]; omega

/-! ## The errors -/
theorem su_ea (O : Fin n → Fin m → Bool) : su (ea O) = su (eb O) := su_comm fun p q => bi (O q p)
theorem errs (ob : Ord (gb sb) (LB D sb)) (oa : Ord (ga sa) (LA D sa)) (ga_lt : ∀ s, ga sa s < 3) :
    errB D sb sa + errA D sb sa ≤ 28 * (MM D sb sa * MM D sb sa * MM D sb sa) ∧
    (su (eb (OL (gb sb) (ga sa) (off D sb sa))) ≤ 1 → su (eb (OR (gb sb) (ga sa) (off D sb sa))) ≤ 1 → errB D sb sa + errA D sb sa = 0) := by
  have e := MM_any (D := D) (sb := sb) (sa := sa)
  have n1 : 0 ≤ su (eb (OL (gb sb) (ga sa) (off D sb sa))) := su_nonneg (eb_nonneg _)
  have n2 : 0 ≤ su (eb (OR (gb sb) (ga sa) (off D sb sa))) := su_nonneg (eb_nonneg _)
  constructor
  · have h1 := err_le ob (gb_lt sb) (eb_nonneg (OL (gb sb) (ga sa) (off D sb sa))) (eb_nonneg (OR (gb sb) (ga sa) (off D sb sa))) (M := MM D sb sa) (by omega) (by omega) (by omega)
    have h2 := err_le oa ga_lt (ea_nonneg (OL (gb sb) (ga sa) (off D sb sa))) (ea_nonneg (OR (gb sb) (ga sa) (off D sb sa))) (M := MM D sb sa) (by omega) (by rw [su_ea]; omega) (by rw [su_ea]; omega)
    unfold errB errA; omega
  · intro h1 h2
    unfold errB errA
    rw [err_small (eb_nonneg _) (eb_nonneg _) h1 h2, err_small (ea_nonneg _) (ea_nonneg _) (by rw [su_ea]; exact h1) (by rw [su_ea]; exact h2)]; rfl
theorem sz_nonneg : 0 ≤ Q4 (SZ D sb sa) := su_nonneg fun v => su_nonneg fun w => su_nonneg fun s => su_nonneg fun t => by
  unfold SZ s0
  cases (LB D sb v w && LA D sa s t && NI D sb sa v w s t)
  · exact Int.le_refl 0
  · exact Int.add_nonneg (bi_nonneg _) (bi_nonneg _)

/-! ## The values if the group `c` of the first part is small -/
theorem sl_c {T : Nat → Int} {c j : Nat} (hc : c < 3) (hj : j < 3) (h1 : T (pl c 1) = 0) (h2 : T (pl c 2) = 0) : (j ≠ pl c 1 → T (pl j 2) = 0) ∧ (j ≠ c → T j = 0) := by
  have p : pl 0 1 = 1 ∧ pl 0 2 = 2 ∧ pl 1 1 = 2 ∧ pl 1 2 = 0 ∧ pl 2 1 = 0 ∧ pl 2 2 = 1 := by decide
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;> rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    simp only [p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2] at * <;> refine ⟨fun g => ?_, fun g => ?_⟩ <;> first | assumption | exact absurd rfl g

/-- the value of the two special corners -/
def W0 (a b : Nat) (sb : Fin n → Nat) (c : Nat) : Int := a * (1 - sl (gb sb) b (pl c 2)) - b - 1 + 2 * sl (gb sb) b (pl c 2)

theorem corner_c {c : Nat} (hc : c < 3) (t0 : sl (ga sa) a c = 2) (t1 : sl (ga sa) a (pl c 1) = 0) (t2 : sl (ga sa) a (pl c 2) = 0) :
    cornerR a b sb sa c = W0 a b sb c ∧ cornerL a b sb sa (pl c 1) = W0 a b sb c := by
  unfold cornerR cornerL W0
  rw [(pl_pl hc).1, (pl_pl hc).2, t0, t1, t2]
  constructor <;> grind
theorem corner_other {c j : Nat} (hc : c < 3) (hj : j < 3) (t1 : sl (ga sa) a (pl c 1) = 0) (t2 : sl (ga sa) a (pl c 2) = 0) (ht : ∀ j, j < 3 → 0 ≤ sl (ga sa) a j) (hu : ∀ j, j < 3 → 0 ≤ sl (gb sb) b j ∧ sl (gb sb) b j ≤ 1) :
    (j ≠ pl c 1 → (b : Int) - 1 ≤ cornerL a b sb sa j) ∧ (j ≠ c → (b : Int) - 1 ≤ cornerR a b sb sa j) := by
  have s := sl_c (T := sl (ga sa) a) hc hj t1 t2
  have p := Int.mul_nonneg (hu j hj).1 (ht (pl j 1) (pl_lt _ _))
  unfold cornerL cornerR
  constructor
  · intro g
    rw [s.1 g]
    have q := Int.mul_nonneg (by omega : 0 ≤ (a : Int)) (by have := hu (pl j 1) (pl_lt _ _); omega : 0 ≤ 1 - sl (gb sb) b (pl j 1))
    grind
  · intro g
    rw [s.2 g]
    have q := Int.mul_nonneg (by omega : 0 ≤ (a : Int)) (by have := hu (pl j 2) (pl_lt _ _); omega : 0 ≤ 1 - sl (gb sb) b (pl j 2))
    grind
/-- an edge that is not at a special corner has a value of at least `a / (2 k)` -/
theorem far_edge {a b k W V : Int} (hk : 1 ≤ k) (ha : 20 * k ≤ a) (_hb : 20 * k ≤ b) (r1 : a ≤ k * (2 * a - b)) (r2 : a ≤ k * b) (hW : -b - 1 ≤ W)
    (h : ∀ g : Int, g ≤ a → g ≤ b → 12 * k * (W + 2 * g) ≤ 12 * k * V + (a + b)) : a ≤ 2 * k * V := by
  have hW' := Int.mul_le_mul_of_nonneg_left hW (by omega : 0 ≤ 12 * k)
  rcases Int.le_total a b with g | g
  · have := h a (Int.le_refl _) g
    have ab : b ≤ 2 * a := by
      rcases (by omega : b ≤ 2 * a ∨ 2 * a - b ≤ -1) with r | r
      · exact r
      · have := Int.mul_le_mul_of_nonneg_left r (by omega : 0 ≤ k); omega
    grind
  · have := h b g (Int.le_refl _)
    grind

variable {k : Nat}
theorem NearAny.val_two (h : NearAny L a b D sb sa) {c : Nat} (hc : c < 3) (hk : 1 ≤ k) (hL : 12000 * k ≤ L) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (ha : 1200 * k ≤ a) (hb : 1200 * k ≤ b)
    (xa : excess (ga sa) a = 0) (xb : excess (gb sb) b = 0) (r1 : (a : Int) ≤ k * (2 * a - b)) (r2 : a ≤ k * b)
    (t0 : sl (ga sa) a c = 2) (t1 : sl (ga sa) a (pl c 1) = 0) (t2 : sl (ga sa) a (pl c 2) = 0) (hu : ∀ j, j < 3 → sl (gb sb) b j ≤ 1) :
    a * (MM D sb sa - kR D sb sa c - kL D sb sa c) + 2 * k * (W0 a b sb c * (kR D sb sa c + kL D sb sa c)) ≤ 2 * k * (valL a b D sb sa + valR a b D sb sa) := by
  have r2' : (a : Int) ≤ k * b := by exact_mod_cast r2
  have ht : ∀ j, j < 3 → 0 ≤ sl (ga sa) a j := fun j hj => sl_nonneg xa hj
  have hu' : ∀ j, j < 3 → 0 ≤ sl (gb sb) b j ∧ sl (gb sb) b j ≤ 1 := fun j hj => ⟨sl_nonneg xb hj, hu j hj⟩
  have cc := corner_c (a := a) (b := b) (sb := sb) hc t0 t1 t2
  have W : -(b : Int) - 1 ≤ W0 a b sb c := by
    have u := hu' (pl c 2) (pl_lt _ _)
    have := Int.mul_nonneg (by omega : 0 ≤ (a : Int)) (by omega : 0 ≤ 1 - sl (gb sb) b (pl c 2))
    unfold W0; omega
  have big : ∀ V : Int, (b : Int) - 1 ≤ V → (a : Int) ≤ 2 * k * V := fun V hV => by
    have := Int.mul_le_mul_of_nonneg_left hV (by omega : 0 ≤ 2 * (k : Int)); grind
  have K12 : ((12 * k : Nat) : Int) = 12 * k := by omega
  have pL : ∀ q p, a * bi (OL (gb sb) (ga sa) (off D sb sa) q p) + (2 * k * W0 a b sb c - a) * bi (sL D sb sa c q p) ≤ 2 * k * (bi (OL (gb sb) (ga sa) (off D sb sa) q p) * edgeL a b D sb sa q p) := by
    intro q p
    cases r : OL (gb sb) (ga sa) (off D sb sa) q p
    · have e : sL D sb sa c q p = false := by unfold sL; rw [r]; rfl
      rw [e, bi_false rfl]; omega
    · have g := h.VL_ge (K := 12 * k) (by omega) (by omega) hm2 hn2 (by omega) (by omega) xa xb (ol_iff r)
      rw [K12] at g
      by_cases j : gb sb q = pl c 1
      · rw [j, cc.2] at g
        by_cases l : lf (LB D sb) q + lf (LA D sa) p = 0
        · have e : sL D sb sa c q p = true := by unfold sL; rw [r, j, Nat.beq_refl, decide_eq_true l]; rfl
          rw [e, bi_true rfl]; simp only [Int.one_mul, Int.mul_one]
          have := Int.mul_le_mul_of_nonneg_left g.1 (by omega : 0 ≤ 2 * (k : Int)); omega
        · have e : sL D sb sa c q p = false := by unfold sL; rw [decide_eq_false l, Bool.and_false, Bool.and_false]
          rw [e, bi_true rfl, bi_false rfl]; simp only [Int.one_mul, Int.mul_one, Int.mul_zero, Int.add_zero]
          have n1 := lf_nonneg (R := LB D sb) q
          have n2 := lf_nonneg (R := LA D sa) p
          have := far_edge (by omega) (by omega) (by omega) r1 r2' W (g.2 (by omega)); omega
      · have e : sL D sb sa c q p = false := by
          unfold sL
          rw [bool_false beq_iff j, Bool.false_and, Bool.and_false]
        rw [e, bi_true rfl, bi_false rfl]; simp only [Int.one_mul, Int.mul_one, Int.mul_zero, Int.add_zero]
        have := big _ (Int.le_trans ((corner_other hc (gb_lt sb q) t1 t2 ht hu').1 j) g.1); omega
  have pR : ∀ q p, a * bi (OR (gb sb) (ga sa) (off D sb sa) q p) + (2 * k * W0 a b sb c - a) * bi (sR D sb sa c q p) ≤ 2 * k * (bi (OR (gb sb) (ga sa) (off D sb sa) q p) * edgeR a b D sb sa q p) := by
    intro q p
    cases r : OR (gb sb) (ga sa) (off D sb sa) q p
    · have e : sR D sb sa c q p = false := by unfold sR; rw [r]; rfl
      rw [e, bi_false rfl]; omega
    · have g := h.VR_ge (K := 12 * k) (by omega) (by omega) hm2 hn2 (by omega) (by omega) xa xb (or_iff r)
      rw [K12] at g
      by_cases j : gb sb q = c
      · rw [j, cc.1] at g
        by_cases l : rg (LB D sb) q + rg (LA D sa) p = 0
        · have e : sR D sb sa c q p = true := by unfold sR; rw [r, j, Nat.beq_refl, decide_eq_true l]; rfl
          rw [e, bi_true rfl]; simp only [Int.one_mul, Int.mul_one]
          have := Int.mul_le_mul_of_nonneg_left g.1 (by omega : 0 ≤ 2 * (k : Int)); omega
        · have e : sR D sb sa c q p = false := by unfold sR; rw [decide_eq_false l, Bool.and_false, Bool.and_false]
          rw [e, bi_true rfl, bi_false rfl]; simp only [Int.one_mul, Int.mul_one, Int.mul_zero, Int.add_zero]
          have n1 := rg_nonneg (R := LB D sb) q
          have n2 := rg_nonneg (R := LA D sa) p
          have := far_edge (by omega) (by omega) (by omega) r1 r2' W (g.2 (by omega)); omega
      · have e : sR D sb sa c q p = false := by
          unfold sR
          rw [bool_false beq_iff j, Bool.false_and, Bool.and_false]
        rw [e, bi_true rfl, bi_false rfl]; simp only [Int.one_mul, Int.mul_one, Int.mul_zero, Int.add_zero]
        have := big _ (Int.le_trans ((corner_other hc (gb_lt sb q) t1 t2 ht hu').2 j) g.1); omega
  have sLs := su_le fun q => su_le fun p => pL q p
  have sRs := su_le fun q => su_le fun p => pR q p
  simp only [su_add, su_smul] at sLs sRs
  have eM := MM_any (D := D) (sb := sb) (sa := sa)
  have e1 : su (eb (OL (gb sb) (ga sa) (off D sb sa))) = su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) := rfl
  have e2 : su (eb (OR (gb sb) (ga sa) (off D sb sa))) = su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) := rfl
  rw [eM, e1, e2]
  unfold kR kL valL valR
  grind
end
end BookCrossing.Stable
