import BookCrossing.Quad.Close
import BookCrossing.Quad.Words
/-!
# Words, pairs of vertices and wrong edges together

A wrong edge between opposite groups can save crossings because of wrong edges to neighbouring groups. But then some letters occur more often than others. Together, every wrong edge between opposite groups still has the value `VL` or `VR`.
This holds for any number of wrong edges.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-! ## Pairs of vertices of a group -/
theorem pair_exact (e x y E F : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hE : 0 ≤ E) (hF : 0 ≤ F) :
    2 * (pos e * (pos e + 1)) - 2 * (E * (E - 1)) - 2 * (F * (F - 1)) - 4 * (E * pos (-e)) - 4 * (F * pos (-e)) ≤ 2 * ((e + x + y) * (e + x + y + 1)) - 4 * (E * y) - 4 * (F * x) := by
  -- it is enough to look at the larger one of `E` and `F`
  have key : ∀ M : Int, 0 ≤ M → 2 * (pos e * (pos e + 1)) - 2 * (M * (M - 1)) - 4 * (M * pos (-e)) ≤ 2 * ((e + x + y) * (e + x + y + 1)) - 4 * (M * (x + y)) := by
    intro M hM
    rcases Int.le_total 0 e with h | h
    · rw [pos_of_nonneg h, pos_of_neg (by omega : -e ≤ 0)]
      rcases (by omega : e + 1 ≤ 2 * M ∨ 2 * M ≤ e) with g | g
      · have p1 := mul_succ_nonneg (e + x + y - M)
        have p2 := Int.mul_nonneg h (by omega : 0 ≤ 2 * M - (e + 1))
        grind
      · -- the left factor grows
        have p1 := Int.mul_nonneg (by omega : 0 ≤ x + y) (by omega : 0 ≤ 2 * e - 2 * M + (x + y) + 1)
        have p2 := mul_succ_nonneg (M - 1)
        grind
    · rw [pos_of_neg h, pos_of_nonneg (by omega : 0 ≤ -e)]
      have p1 := mul_succ_nonneg (e + x + y - M)
      grind
  have a1 := mul_succ_nonneg (E - 1)
  have a2 := mul_succ_nonneg (F - 1)
  have a3 := Int.mul_nonneg hE (pos_nonneg (-e))
  have a4 := Int.mul_nonneg hF (pos_nonneg (-e))
  rcases Int.le_total F E with g | g
  · have k := key E hE
    have p := Int.mul_nonneg (by omega : 0 ≤ E - F) hx
    grind
  · have k := key F hF
    have p := Int.mul_nonneg (by omega : 0 ≤ F - E) hy
    grind
section
variable {n : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool}
theorem pair_sum_exact (e x y E F : Fin n → Int) (he : ∀ v w, R v w = true → e v = e w) (hx : ∀ v, 0 ≤ x v) (hy : ∀ v, 0 ≤ y v) (hE : ∀ v, 0 ≤ E v) (hF : ∀ v, 0 ≤ F v) :
    (su fun v => su fun w => bi (R v w) * (2 * (pos (e v) * (pos (e v) + 1)))) - (su fun v => rg R v * (2 * (E v * (E v - 1)) + 4 * (E v * pos (-e v)))) - (su fun w => lf R w * (2 * (F w * (F w - 1)) + 4 * (F w * pos (-e w)))) ≤
      (su fun v => su fun w => bi (R v w) * (2 * ((e v + x v + y w) * (e v + x v + y w + 1)))) - 4 * (su fun v => E v * su fun w => bi (R v w) * y w) - 4 * su fun w => F w * su fun v => bi (R v w) * x v := by
  have e1 : (su fun v => rg R v * (2 * (E v * (E v - 1)) + 4 * (E v * pos (-e v)))) = su fun v => su fun w => bi (R v w) * (2 * (E v * (E v - 1)) + 4 * (E v * pos (-e v))) := su_congr fun v => (su_smul' _ _).symm
  have e2 : (su fun w => lf R w * (2 * (F w * (F w - 1)) + 4 * (F w * pos (-e w)))) = su fun v => su fun w => bi (R v w) * (2 * (F w * (F w - 1)) + 4 * (F w * pos (-e w))) := by
    rw [su_comm fun v w => bi (R v w) * (2 * (F w * (F w - 1)) + 4 * (F w * pos (-e w)))]
    exact su_congr fun v => (su_smul' _ _).symm
  have e3 : (su fun v => E v * su fun w => bi (R v w) * y w) = su fun v => su fun w => bi (R v w) * (E v * y w) :=
    su_congr fun v => by rw [← su_smul]; exact su_congr fun w => Int.mul_left_comm _ _ _
  have e4 : (su fun w => F w * su fun v => bi (R v w) * x v) = su fun v => su fun w => bi (R v w) * (F w * x v) := by
    rw [su_comm fun v w => bi (R v w) * (F w * x v)]
    exact su_congr fun v => by rw [← su_smul]; exact su_congr fun w => Int.mul_left_comm _ _ _
  rw [e1, e2, e3, e4, ← su_smul, ← su_smul, ← su_sub, ← su_sub, ← su_sub, ← su_sub]
  refine su_le fun v => ?_
  rw [← su_smul, ← su_smul, ← su_sub, ← su_sub, ← su_sub, ← su_sub]
  refine su_le fun w => ?_
  have h : bi (R v w) * (2 * (pos (e v) * (pos (e v) + 1)) - 2 * (E v * (E v - 1)) - 2 * (F w * (F w - 1)) - 4 * (E v * pos (-e v)) - 4 * (F w * pos (-e w))) ≤
      bi (R v w) * (2 * ((e v + x v + y w) * (e v + x v + y w + 1)) - 4 * (E v * y w) - 4 * (F w * x v)) := bi_mul_le fun r => by
    have := pair_exact (e v) (x v) (y w) (E v) (F w) (hx v) (hy w) (hE v) (hF w)
    rwa [← he v w r]
  grind
end

/-! ## Edges between opposite groups -/
section
variable {n m : Nat} {J : Fin n → Nat} {I : Fin m → Nat} {Rb : Fin n → Fin n → Bool} {Ra : Fin m → Fin m → Bool} (O : Fin n → Fin m → Bool)
/-- the value of the edge `q p` -/
def edgeVal (Rb : Fin n → Fin n → Bool) (Ra : Fin m → Fin m → Bool) (H : Fin n → Fin m → Int) (u : Fin n → Int) (v : Fin m → Int) (q : Fin n) (p : Fin m) : Int :=
  4 * H q p - 4 * (rg Rb q * lf Ra p) - 4 * (rg Ra p * lf Rb q) - 4 * (rg Rb q * u q) - 4 * (rg Ra p * v p)
theorem type_exact (hb : Ord J Rb) (ha : Ord I Ra) (cb ca : Nat → Nat) (hO : ∀ q p, O q p = true → I p = ca (J q)) (hO' : ∀ q p, O q p = true → J q = cb (I p))
    (H : Fin n → Fin m → Int) (u : Fin n → Int) (v : Fin m → Int) :
    (su fun q => su fun p => bi (O q p) * edgeVal Rb Ra H u v q p) ≤ 4 * (su fun q => su fun p => bi (O q p) * H q p)
      - (su fun q => rg Rb q * (2 * (eb O q * (eb O q - 1)) + 4 * (eb O q * u q))) - su fun p => rg Ra p * (2 * (ea O p * (ea O p - 1)) + 4 * (ea O p * v p)) := by
  have h1 : (su fun q => rg Rb q * (2 * (eb O q * (eb O q - 1)) + 4 * (eb O q * u q))) ≤ su fun q => su fun p => bi (O q p) * (4 * (rg Rb q * lf Ra p) + 4 * (rg Rb q * u q)) := by
    refine su_le fun q => ?_
    have g1 := ha.rank (O q) (ca (J q)) fun p e => hO q p e
    have g0 : (su fun p => bi (O q p) * (2 * lf Ra p + 1)) = 2 * (su fun p => bi (O q p) * lf Ra p) + eb O q := by
      unfold eb
      rw [← su_smul, ← su_add]
      exact su_congr fun p => by grind
    rw [g0] at g1
    have g1 : eb O q * (eb O q - 1) ≤ 2 * su fun p => bi (O q p) * lf Ra p := by
      have : eb O q * eb O q ≤ 2 * (su fun p => bi (O q p) * lf Ra p) + eb O q := g1
      rw [Int.mul_sub, Int.mul_one]; omega
    have g2 := Int.mul_le_mul_of_nonneg_left g1 (rg_nonneg (R := Rb) q)
    have g3 : (su fun p => bi (O q p) * (4 * (rg Rb q * lf Ra p) + 4 * (rg Rb q * u q))) = 4 * (rg Rb q * su fun p => bi (O q p) * lf Ra p) + 4 * (rg Rb q * u q) * eb O q := by
      unfold eb
      rw [← su_smul, ← su_smul, ← su_smul, ← su_add]
      exact su_congr fun p => by grind
    rw [g3]
    grind
  have h2 : (su fun p => rg Ra p * (2 * (ea O p * (ea O p - 1)) + 4 * (ea O p * v p))) ≤ su fun q => su fun p => bi (O q p) * (4 * (rg Ra p * lf Rb q) + 4 * (rg Ra p * v p)) := by
    rw [su_comm fun q p => bi (O q p) * (4 * (rg Ra p * lf Rb q) + 4 * (rg Ra p * v p))]
    refine su_le fun p => ?_
    have g1 := hb.rank (fun q => O q p) (cb (I p)) fun q e => hO' q p e
    have g0 : (su fun q => bi (O q p) * (2 * lf Rb q + 1)) = 2 * (su fun q => bi (O q p) * lf Rb q) + ea O p := by
      unfold ea
      rw [← su_smul, ← su_add]
      exact su_congr fun q => by grind
    rw [g0] at g1
    have g1 : ea O p * (ea O p - 1) ≤ 2 * su fun q => bi (O q p) * lf Rb q := by
      have : ea O p * ea O p ≤ 2 * (su fun q => bi (O q p) * lf Rb q) + ea O p := g1
      rw [Int.mul_sub, Int.mul_one]; omega
    have g2 := Int.mul_le_mul_of_nonneg_left g1 (rg_nonneg (R := Ra) p)
    have g3 : (su fun q => bi (O q p) * (4 * (rg Ra p * lf Rb q) + 4 * (rg Ra p * v p))) = 4 * (rg Ra p * su fun q => bi (O q p) * lf Rb q) + 4 * (rg Ra p * v p) * ea O p := by
      unfold ea
      rw [← su_smul, ← su_smul, ← su_smul, ← su_add]
      exact su_congr fun q => by grind
    rw [g3]
    grind
  have h3 : (su fun q => su fun p => bi (O q p) * edgeVal Rb Ra H u v q p) = su fun q => su fun p => 4 * (bi (O q p) * H q p) - bi (O q p) * (4 * (rg Rb q * lf Ra p) + 4 * (rg Rb q * u q)) - bi (O q p) * (4 * (rg Ra p * lf Rb q) + 4 * (rg Ra p * v p)) := by
    refine su_congr fun q => su_congr fun p => ?_
    unfold edgeVal; grind
  rw [h3, su_congr fun q => (su_sub _ _).trans (congrArg (· - _) ((su_sub _ _).trans (congrArg (· - _) (su_smul _ _)))), su_sub, su_sub, su_smul]
  omega
end

/-! ## Everything together -/
section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- the value of a wrong edge between opposite groups with `f = 2` -/
def VL (a b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Fin n → Fin m → Int :=
  edgeVal (LB D sb) (LA D sa) (HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (fun q => pos (-dev (ga sa) a (pl (gb sb q) 1))) (fun p => pos (-dev (gb sb) b (pl (ga sa p) 2)))
/-- the value of a wrong edge between opposite groups with `f = 1` -/
def VR (a b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Fin n → Fin m → Int :=
  edgeVal (fun x y => LB D sb y x) (fun x y => LA D sa y x) (HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (fun q => pos (-dev (ga sa) a (pl (gb sb q) 1))) (fun p => pos (-dev (gb sb) b (pl (ga sa p) 2)))
/-- words, pairs and wrong edges together -/
theorem Close.combine_inv (h : Close L a b D sb sa) :
    (su fun v => su fun w => bi (LB D sb v w) * (2 * (pos (dev (ga sa) a (pl (gb sb v) 1)) * (pos (dev (ga sa) a (pl (gb sb v) 1)) + 1)))) +
      (su fun s => su fun t => bi (LA D sa s t) * (2 * (pos (dev (gb sb) b (pl (ga sa s) 2)) * (pos (dev (gb sb) b (pl (ga sa s) 2)) + 1)))) +
      (su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * VL a b D sb sa q p) +
      (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * VR a b D sb sa q p) +
      4 * (su fun q => su fun p => bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p) ≤
      PB a D sb sa + PA b D sb sa + 4 * Q4 (NQ D sb sa) := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have t1 := type_exact (OL (gb sb) (ga sa) (off D sb sa)) ob oa (fun i => pl i 2) (fun j => pl j 1) (fun q p r => ol_iff r) (fun q p r => opp_rev (gb_lt sb q) (ol_iff r)) (HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa))
    (fun q => pos (-dev (ga sa) a (pl (gb sb q) 1))) (fun p => pos (-dev (gb sb) b (pl (ga sa p) 2)))
  have t2 := type_exact (OR (gb sb) (ga sa) (off D sb sa)) ob.rev oa.rev (fun i => pl i 2) (fun j => pl j 1) (fun q p r => or_iff r) (fun q p r => opp_rev (gb_lt sb q) (or_iff r)) (HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa))
    (fun q => pos (-dev (ga sa) a (pl (gb sb q) 1))) (fun p => pos (-dev (gb sb) b (pl (ga sa p) 2)))
  have s1 := type_split (Rb := LB D sb) (Ra := LA D sa) (OL (gb sb) (ga sa) (off D sb sa)) (HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (lam (gb sb) (ga sa) (off D sb sa)) (sig (gb sb) (ga sa) (off D sb sa))
  have s2 := type_split (Rb := fun x y => LB D sb y x) (Ra := fun x y => LA D sa y x) (OR (gb sb) (ga sa) (off D sb sa)) (HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (rho (gb sb) (ga sa) (off D sb sa)) (mu (gb sb) (ga sa) (off D sb sa))
  have p1 := pair_sum_exact (R := LB D sb) (fun v => dev (ga sa) a (pl (gb sb v) 1)) (rho (gb sb) (ga sa) (off D sb sa)) (lam (gb sb) (ga sa) (off D sb sa)) (eb (OL (gb sb) (ga sa) (off D sb sa))) (eb (OR (gb sb) (ga sa) (off D sb sa)))
    (fun v w r => by rw [ob.grp v w r]) (fun _ => su_nonneg fun _ => bi_nonneg _) (fun _ => su_nonneg fun _ => bi_nonneg _) (eb_nonneg _) (eb_nonneg _)
  have p2 := pair_sum_exact (R := LA D sa) (fun s => dev (gb sb) b (pl (ga sa s) 2)) (mu (gb sb) (ga sa) (off D sb sa)) (sig (gb sb) (ga sa) (off D sb sa)) (ea (OL (gb sb) (ga sa) (off D sb sa))) (ea (OR (gb sb) (ga sa) (off D sb sa)))
    (fun v w r => by rw [oa.grp v w r]) (fun _ => su_nonneg fun _ => bi_nonneg _) (fun _ => su_nonneg fun _ => bi_nonneg _) (ea_nonneg _) (ea_nonneg _)
  have z := terms_sum (IV D sb sa) ob oa (gb_lt sb) h.ga_lt (off_lt D sb sa)
  rw [s1] at z
  have z := (congrArg (· ≤ _) (congrArg (· + _) (congrArg (_ + ·) s2))).mp z
  unfold PB PA VL VR
  have e : Q4 (NQ D sb sa) = Q4 fun v w s t => ne v w * (ne s t * PS (IV D sb sa) (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) v s w t) := rfl
  rw [← e] at z
  have t2 : _ ≤ 4 * (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) q p) -
      (su fun q => lf (LB D sb) q * (2 * (eb (OR (gb sb) (ga sa) (off D sb sa)) q * (eb (OR (gb sb) (ga sa) (off D sb sa)) q - 1)) + 4 * (eb (OR (gb sb) (ga sa) (off D sb sa)) q * pos (-dev (ga sa) a (pl (gb sb q) 1))))) -
      su fun p => lf (LA D sa) p * (2 * (ea (OR (gb sb) (ga sa) (off D sb sa)) p * (ea (OR (gb sb) (ga sa) (off D sb sa)) p - 1)) + 4 * (ea (OR (gb sb) (ga sa) (off D sb sa)) p * pos (-dev (gb sb) b (pl (ga sa p) 2)))) := t2
  omega
end
end BookCrossing.Stable
