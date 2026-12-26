import BookCrossing.Sharp.Few
/-!
# The sum of all terms if there are few wrong edges between opposite groups
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {n m : Nat}
/-- the value of an edge if there are few wrong edges -/
def gval (Rb : Fin n → Fin n → Bool) (Ra : Fin m → Fin m → Bool) (H : Fin n → Fin m → Int) (u : Fin n → Int) (v : Fin m → Int) (q : Fin n) (p : Fin m) : Int :=
  H q p - rg Rb q * u q - rg Ra p * v p
theorem gval_sum (O : Fin n → Fin m → Bool) (Rb : Fin n → Fin n → Bool) (Ra : Fin m → Fin m → Bool) (H : Fin n → Fin m → Int) (u : Fin n → Int) (v : Fin m → Int) :
    (su fun q => su fun p => bi (O q p) * gval Rb Ra H u v q p) = (su fun q => su fun p => bi (O q p) * H q p) - (su fun q => rg Rb q * (eb O q * u q)) - su fun p => rg Ra p * (ea O p * v p) := by
  have e1 : (su fun q => rg Rb q * (eb O q * u q)) = su fun q => su fun p => bi (O q p) * (rg Rb q * u q) := su_congr fun q => by
    rw [su_smul']; unfold eb; grind
  have e2 : (su fun p => rg Ra p * (ea O p * v p)) = su fun q => su fun p => bi (O q p) * (rg Ra p * v p) := by
    rw [su_comm fun q p => bi (O q p) * (rg Ra p * v p)]
    exact su_congr fun p => by rw [su_smul']; unfold ea; grind
  rw [e1, e2, ← su_sub, ← su_sub]
  refine su_congr fun q => ?_
  rw [← su_sub, ← su_sub]
  exact su_congr fun p => by unfold gval; grind
theorem ea_eb (O : Fin n → Fin m → Bool) : su (ea O) = su (eb O) := (su_comm fun q p => bi (O q p)).symm
end

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- the value of a wrong edge between opposite groups with `f = 2` -/
def GL (a b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Fin n → Fin m → Int :=
  gval (LB D sb) (LA D sa) (HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (fun q => -dev (ga sa) a (pl (gb sb q) 1)) (fun p => -dev (gb sb) b (pl (ga sa p) 2))
/-- the value of a wrong edge between opposite groups with `f = 1` -/
def GR (a b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Fin n → Fin m → Int :=
  gval (fun x y => LB D sb y x) (fun x y => LA D sa y x) (HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (fun q => -dev (ga sa) a (pl (gb sb q) 1)) (fun p => -dev (gb sb) b (pl (ga sa p) 2))

theorem dev_neg {n : Nat} {J : Fin n → Nat} {b j : Nat} (h : excess J b = 0) (hj : j < 3) : dev J b j ≤ 0 := by
  have p0 := pos_nonneg (dev J b 0)
  have p1 := pos_nonneg (dev J b 1)
  have p2 := pos_nonneg (dev J b 2)
  have q0 := le_pos (dev J b 0)
  have q1 := le_pos (dev J b 1)
  have q2 := le_pos (dev J b 2)
  unfold excess at h
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega

/-- **Words, pairs and wrong edges together** if there are at most `C` wrong edges between opposite groups and no pairs in the wrong order. -/
theorem NearAny.combine_few (h : NearAny L a b D sb sa) (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0) {C : Int} (hM : MM D sb sa ≤ C) (hI : ∀ q p, IV D sb sa q p = false) :
    4 * (su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * GL a b D sb sa q p) + 4 * (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * GR a b D sb sa q p) ≤
      PBx a D sb sa + PAx b D sb sa + 4 * Q4 (NQ D sb sa) + 24 * ((2 * C + 1) * (C * C)) := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have s1 := type_split (Rb := LB D sb) (Ra := LA D sa) (OL (gb sb) (ga sa) (off D sb sa)) (HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (lam (gb sb) (ga sa) (off D sb sa)) (sig (gb sb) (ga sa) (off D sb sa))
  have s2 := type_split (Rb := fun x y => LB D sb y x) (Ra := fun x y => LA D sa y x) (OR (gb sb) (ga sa) (off D sb sa)) (HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (rho (gb sb) (ga sa) (off D sb sa)) (mu (gb sb) (ga sa) (off D sb sa))
  have MM' := MM_any (D := D) (sb := sb) (sa := sa)
  have M1 : 0 ≤ su (eb (OL (gb sb) (ga sa) (off D sb sa))) := su_nonneg (eb_nonneg _)
  have M2 : 0 ≤ su (eb (OR (gb sb) (ga sa) (off D sb sa))) := su_nonneg (eb_nonneg _)
  have p1 := pair_sum_few ob (gb_lt sb) (fun v => -dev (ga sa) a (pl (gb sb v) 1)) (rho (gb sb) (ga sa) (off D sb sa)) (lam (gb sb) (ga sa) (off D sb sa)) (eb (OL (gb sb) (ga sa) (off D sb sa))) (eb (OR (gb sb) (ga sa) (off D sb sa)))
    (fun v w r => by rw [ob.grp v w r]) (fun v => by have := dev_neg hX (pl_lt (gb sb v) 1); omega) (fun _ => su_nonneg fun _ => bi_nonneg _) (fun _ => su_nonneg fun _ => bi_nonneg _) (eb_nonneg _) (eb_nonneg _) (C := C) (by omega) (by omega)
  have p2 := pair_sum_few oa h.ga_lt (fun s => -dev (gb sb) b (pl (ga sa s) 2)) (mu (gb sb) (ga sa) (off D sb sa)) (sig (gb sb) (ga sa) (off D sb sa)) (ea (OL (gb sb) (ga sa) (off D sb sa))) (ea (OR (gb sb) (ga sa) (off D sb sa)))
    (fun v w r => by rw [oa.grp v w r]) (fun v => by have := dev_neg hY (pl_lt (ga sa v) 2); omega) (fun _ => su_nonneg fun _ => bi_nonneg _) (fun _ => su_nonneg fun _ => bi_nonneg _) (ea_nonneg _) (ea_nonneg _) (C := C) (by rw [ea_eb]; omega) (by rw [ea_eb]; omega)
  have z := terms_sum_full (IV D sb sa) ob oa (gb_lt sb) h.ga_lt (off_lt D sb sa)
  have z0 : (su fun q => su fun p => bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p) = 0 := su_zero fun q => su_zero fun p => by rw [hI, bi_false rfl, Int.zero_mul]
  rw [s1, z0] at z
  have z := (congrArg (· ≤ _) (congrArg (· + _) (congrArg (_ + ·) s2))).mp z
  have e : Q4 (NQ D sb sa) = Q4 fun v w s t => ne v w * (ne s t * PS (IV D sb sa) (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) v s w t) := rfl
  rw [← e] at z
  unfold GL GR
  rw [gval_sum, gval_sum]
  unfold PBx PAx
  simp only [Int.neg_neg] at p1 p2
  have r1 : ∀ q, rg (fun x y => LB D sb y x) q = lf (LB D sb) q := fun _ => rfl
  have r2 : ∀ q, rg (fun x y => LA D sa y x) q = lf (LA D sa) q := fun _ => rfl
  simp only [r1, r2]
  omega
end
end BookCrossing.Stable
