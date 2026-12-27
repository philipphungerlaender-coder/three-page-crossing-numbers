import BookCrossing.Exact.Few
import BookCrossing.Exact.Total
/-!
# Words, pairs of vertices and wrong edges together, with a small loss in the first part

`Close.combine_sharp` is similar to `Close.combine_inv`, but the losses at the vertices of the first part are not divided among the wrong edges. They are collected in the two terms `over`,
which are small if the first part has many vertices compared with the quotient of `n` and `m` (`over_sharp`).
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem pair_split (e x y E F : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hE : 0 ≤ E) (hF : 0 ≤ F) :
    2 * (pos e * (pos e + 1)) - (4 * (E * pos (y - pos (-e))) - 2 * (pos (y - pos (-e)) * (pos (y - pos (-e)) + 1))) - (4 * (F * pos (x - pos (-e))) - 2 * (pos (x - pos (-e)) * (pos (x - pos (-e)) + 1)))
      - 4 * (E * pos (-e)) - 4 * (F * pos (-e)) ≤ 2 * ((e + x + y) * (e + x + y + 1)) - 4 * (E * y) - 4 * (F * x) := by
  rcases Int.le_total 0 e with h | h
  · rw [pos_of_nonneg h, pos_of_neg (by omega : -e ≤ 0), Int.sub_zero, Int.sub_zero, pos_of_nonneg hx, pos_of_nonneg hy]
    have p1 := Int.mul_nonneg h (by omega : 0 ≤ x + y)
    have p2 := Int.mul_nonneg hx hy
    grind
  · rw [pos_of_neg h, pos_of_nonneg (by omega : 0 ≤ -e)]
    have k := cost_eq (-e) x y E F
    have c := cost_nonneg (t := -e) (by omega) hx hy hE hF
    rw [Int.neg_neg] at k
    omega

section
variable {n : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool}
theorem pair_sum_split (e x y E F : Fin n → Int) (he : ∀ v w, R v w = true → e v = e w) (hx : ∀ v, 0 ≤ x v) (hy : ∀ v, 0 ≤ y v) (hE : ∀ v, 0 ≤ E v) (hF : ∀ v, 0 ≤ F v) :
    (su fun v => su fun w => bi (R v w) * (2 * (pos (e v) * (pos (e v) + 1)))) - over R E (fun w => pos (y w - pos (-e w))) - over (fun v w => R w v) F (fun v => pos (x v - pos (-e v)))
      - (su fun v => rg R v * (4 * (E v * pos (-e v)))) - (su fun w => lf R w * (4 * (F w * pos (-e w)))) ≤
      (su fun v => su fun w => bi (R v w) * (2 * ((e v + x v + y w) * (e v + x v + y w + 1)))) - 4 * (su fun v => E v * su fun w => bi (R v w) * y w) - 4 * su fun w => F w * su fun v => bi (R v w) * x v := by
  have e1 : (su fun v => rg R v * (4 * (E v * pos (-e v)))) = su fun v => su fun w => bi (R v w) * (4 * (E v * pos (-e v))) := su_congr fun v => (su_smul' _ _).symm
  have e2 : (su fun w => lf R w * (4 * (F w * pos (-e w)))) = su fun v => su fun w => bi (R v w) * (4 * (F w * pos (-e w))) := by
    rw [su_comm fun v w => bi (R v w) * (4 * (F w * pos (-e w)))]
    exact su_congr fun v => (su_smul' _ _).symm
  have e3 : (su fun v => E v * su fun w => bi (R v w) * y w) = su fun v => su fun w => bi (R v w) * (E v * y w) :=
    su_congr fun v => by rw [← su_smul]; exact su_congr fun w => Int.mul_left_comm _ _ _
  have e4 : (su fun w => F w * su fun v => bi (R v w) * x v) = su fun v => su fun w => bi (R v w) * (F w * x v) := by
    rw [su_comm fun v w => bi (R v w) * (F w * x v)]
    exact su_congr fun v => by rw [← su_smul]; exact su_congr fun w => Int.mul_left_comm _ _ _
  have e5 : over R E (fun w => pos (y w - pos (-e w))) = su fun v => su fun w => bi (R v w) * (4 * (E v * pos (y w - pos (-e w))) - 2 * (pos (y w - pos (-e w)) * (pos (y w - pos (-e w)) + 1))) :=
    su_comm fun w v => bi (R v w) * (4 * (E v * pos (y w - pos (-e w))) - 2 * (pos (y w - pos (-e w)) * (pos (y w - pos (-e w)) + 1)))
  have e6 : over (fun v w => R w v) F (fun v => pos (x v - pos (-e v))) = su fun v => su fun w => bi (R v w) * (4 * (F w * pos (x v - pos (-e v))) - 2 * (pos (x v - pos (-e v)) * (pos (x v - pos (-e v)) + 1))) := rfl
  rw [e1, e2, e3, e4, e5, e6, ← su_smul, ← su_smul, ← su_sub, ← su_sub, ← su_sub, ← su_sub, ← su_sub, ← su_sub]
  refine su_le fun v => ?_
  rw [← su_smul, ← su_smul, ← su_sub, ← su_sub, ← su_sub, ← su_sub, ← su_sub, ← su_sub]
  refine su_le fun w => ?_
  have h : bi (R v w) * (2 * (pos (e v) * (pos (e v) + 1)) - (4 * (E v * pos (y w - pos (-e w))) - 2 * (pos (y w - pos (-e w)) * (pos (y w - pos (-e w)) + 1)))
      - (4 * (F w * pos (x v - pos (-e v))) - 2 * (pos (x v - pos (-e v)) * (pos (x v - pos (-e v)) + 1))) - 4 * (E v * pos (-e v)) - 4 * (F w * pos (-e w))) ≤
      bi (R v w) * (2 * ((e v + x v + y w) * (e v + x v + y w + 1)) - 4 * (E v * y w) - 4 * (F w * x v)) := bi_mul_le fun r => by
    have := pair_split (e v) (x v) (y w) (E v) (F w) (hx v) (hy w) (hE v) (hF w)
    rwa [← he v w r]
  grind
/-- **The loss is small** if there are many vertices: `Y w` edges to a neighbouring group at `w` save at most `C` crossings each, but cost something for all vertices before `w`. -/
theorem over_sharp (o : Ord J R) (hJ : ∀ w, J w < 3) {E Y : Fin n → Int} (hE : ∀ v, 0 ≤ E v) (hY : ∀ v, 0 ≤ Y v) {C r : Int} (hC : su E ≤ C) (hr : 1 ≤ r) :
    r * over R E Y ≤ 2 * (C * C) * n + 6 * (r * (C * C) * (2 * r + 1)) := by
  have C0 : 0 ≤ C := Int.le_trans (su_nonneg hE) hC
  have CC := mul_self_nonneg C
  have k : ∀ w, r * (su fun v => bi (R v w) * (4 * (E v * Y w) - 2 * (Y w * (Y w + 1)))) ≤ 2 * (C * C) + bi (decide (lf R w ≤ r)) * (2 * (r * (C * C))) := by
    intro w
    have e : (su fun v => bi (R v w) * (4 * (E v * Y w) - 2 * (Y w * (Y w + 1)))) = 4 * (Y w * su fun v => bi (R v w) * E v) - 2 * (Y w * (Y w + 1) * lf R w) := by
      unfold lf
      rw [← su_smul, ← su_smul, ← su_smul, ← su_smul, ← su_sub]
      exact su_congr fun v => by grind
    rw [e]
    have a1 : (su fun v => bi (R v w) * E v) ≤ C := Int.le_trans (su_le fun v => by have := Int.mul_le_mul_of_nonneg_right (bi_01 (R v w)).2 (hE v); omega) hC
    have a2 : (su fun v => bi (R v w) * E v) ≤ C * lf R w := by
      unfold lf
      rw [← su_smul]
      refine su_le fun v => ?_
      rw [Int.mul_comm C]
      exact bi_mul_le fun _ => Int.le_trans (su_ge hE v) hC
    have l0 := lf_nonneg (R := R) w
    have y0 := hY w
    generalize (su fun v => bi (R v w) * E v) = S at *
    generalize lf R w = l at *
    generalize Y w = y at *
    have b1 := Int.mul_le_mul_of_nonneg_left a1 y0
    have b2 := Int.mul_le_mul_of_nonneg_left a2 y0
    by_cases g : l ≤ r
    · rw [bi_true (decide_eq_true g), Int.one_mul]
      have m : 4 * (y * S) - 2 * (y * (y + 1) * l) ≤ 2 * (C * C) := by
        rcases (by omega : l = 0 ∨ 1 ≤ l) with f | f
        · rw [f, Int.mul_zero, Int.mul_zero] at b2
          rw [f, Int.mul_zero]; omega
        · have b3 := Int.mul_le_mul_of_nonneg_left f (Int.mul_nonneg y0 (by omega : 0 ≤ y + 1))
          have b4 := mul_self_nonneg (y - C)
          grind
      have := Int.mul_le_mul_of_nonneg_left m (by omega : 0 ≤ r)
      grind
    · rw [bi_false (decide_eq_false g), Int.zero_mul, Int.add_zero]
      have b3 := Int.mul_le_mul_of_nonneg_left (by omega : r ≤ l) (Int.mul_nonneg (by omega : 0 ≤ r) (mul_self_nonneg y))
      have b4 := mul_self_nonneg (r * y - C)
      have b5 := Int.mul_le_mul_of_nonneg_left b1 (by omega : 0 ≤ r)
      have b6 := Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ r) y0) l0
      grind
  unfold over
  rw [← su_smul]
  refine Int.le_trans (su_le k) ?_
  rw [su_add, su_const, su_smul']
  have h1 := Int.mul_le_mul_of_nonneg_right (few_before o hJ (by omega : 0 ≤ r)) (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) (Int.mul_nonneg (by omega : 0 ≤ r) CC))
  grind
end

section
variable {n m : Nat} {J : Fin n → Nat} {I : Fin m → Nat} {Rb : Fin n → Fin n → Bool} {Ra : Fin m → Fin m → Bool} (O : Fin n → Fin m → Bool)
theorem type_sharp (ha : Ord I Ra) (ca : Nat → Nat) (hO : ∀ q p, O q p = true → I p = ca (J q))
    (H : Fin n → Fin m → Int) (u : Fin n → Int) (v : Fin m → Int) :
    (su fun q => su fun p => bi (O q p) * (edgeVal Rb Ra H u v q p + 4 * (rg Ra p * lf Rb q))) ≤ 4 * (su fun q => su fun p => bi (O q p) * H q p)
      - (su fun q => rg Rb q * (2 * (eb O q * (eb O q - 1)) + 4 * (eb O q * u q))) - su fun p => rg Ra p * (4 * (ea O p * v p)) := by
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
  have h2 : (su fun p => rg Ra p * (4 * (ea O p * v p))) = su fun q => su fun p => bi (O q p) * (4 * (rg Ra p * v p)) := by
    rw [su_comm fun q p => bi (O q p) * (4 * (rg Ra p * v p))]
    refine su_congr fun p => ?_
    unfold ea
    rw [su_smul']; grind
  have h3 : (su fun q => su fun p => bi (O q p) * (edgeVal Rb Ra H u v q p + 4 * (rg Ra p * lf Rb q))) =
      su fun q => su fun p => 4 * (bi (O q p) * H q p) - bi (O q p) * (4 * (rg Rb q * lf Ra p) + 4 * (rg Rb q * u q)) - bi (O q p) * (4 * (rg Ra p * v p)) := by
    refine su_congr fun q => su_congr fun p => ?_
    unfold edgeVal; grind
  rw [h3, su_congr fun q => (su_sub _ _).trans (congrArg (· - _) ((su_sub _ _).trans (congrArg (· - _) (su_smul _ _)))), su_sub, su_sub, su_smul, h2]
  omega
end

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- the losses in the first part -/
def OA (b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Int :=
  over (LA D sa) (ea (OL (gb sb) (ga sa) (off D sb sa))) (fun t => pos (sig (gb sb) (ga sa) (off D sb sa) t - pos (-dev (gb sb) b (pl (ga sa t) 2)))) +
    over (fun s t => LA D sa t s) (ea (OR (gb sb) (ga sa) (off D sb sa))) (fun s => pos (mu (gb sb) (ga sa) (off D sb sa) s - pos (-dev (gb sb) b (pl (ga sa s) 2))))
/-- words, pairs and wrong edges together -/
theorem Close.combine_sharp (h : Close L a b D sb sa) :
    (su fun v => su fun w => bi (LB D sb v w) * (2 * (pos (dev (ga sa) a (pl (gb sb v) 1)) * (pos (dev (ga sa) a (pl (gb sb v) 1)) + 1)))) +
      (su fun s => su fun t => bi (LA D sa s t) * (2 * (pos (dev (gb sb) b (pl (ga sa s) 2)) * (pos (dev (gb sb) b (pl (ga sa s) 2)) + 1)))) +
      (su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * (VL a b D sb sa q p + 4 * (rg (LA D sa) p * lf (LB D sb) q))) +
      (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * (VR a b D sb sa q p + 4 * (lf (LA D sa) p * rg (LB D sb) q))) +
      4 * (su fun q => su fun p => bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p) ≤
      PB a D sb sa + PA b D sb sa + 4 * Q4 (NQ D sb sa) + OA b D sb sa := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have t1 := type_sharp (Rb := LB D sb) (OL (gb sb) (ga sa) (off D sb sa)) oa (fun j => pl j 1) (fun q p r => ol_iff r) (HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa))
    (fun q => pos (-dev (ga sa) a (pl (gb sb q) 1))) (fun p => pos (-dev (gb sb) b (pl (ga sa p) 2)))
  have t2 := type_sharp (Rb := fun x y => LB D sb y x) (OR (gb sb) (ga sa) (off D sb sa)) oa.rev (fun j => pl j 1) (fun q p r => or_iff r) (HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa))
    (fun q => pos (-dev (ga sa) a (pl (gb sb q) 1))) (fun p => pos (-dev (gb sb) b (pl (ga sa p) 2)))
  have s1 := type_split (Rb := LB D sb) (Ra := LA D sa) (OL (gb sb) (ga sa) (off D sb sa)) (HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (lam (gb sb) (ga sa) (off D sb sa)) (sig (gb sb) (ga sa) (off D sb sa))
  have s2 := type_split (Rb := fun x y => LB D sb y x) (Ra := fun x y => LA D sa y x) (OR (gb sb) (ga sa) (off D sb sa)) (HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (rho (gb sb) (ga sa) (off D sb sa)) (mu (gb sb) (ga sa) (off D sb sa))
  have p1 := pair_sum_exact (R := LB D sb) (fun v => dev (ga sa) a (pl (gb sb v) 1)) (rho (gb sb) (ga sa) (off D sb sa)) (lam (gb sb) (ga sa) (off D sb sa)) (eb (OL (gb sb) (ga sa) (off D sb sa))) (eb (OR (gb sb) (ga sa) (off D sb sa)))
    (fun v w r => by rw [ob.grp v w r]) (fun _ => su_nonneg fun _ => bi_nonneg _) (fun _ => su_nonneg fun _ => bi_nonneg _) (eb_nonneg _) (eb_nonneg _)
  have p2 := pair_sum_split (R := LA D sa) (fun s => dev (gb sb) b (pl (ga sa s) 2)) (mu (gb sb) (ga sa) (off D sb sa)) (sig (gb sb) (ga sa) (off D sb sa)) (ea (OL (gb sb) (ga sa) (off D sb sa))) (ea (OR (gb sb) (ga sa) (off D sb sa)))
    (fun v w r => by rw [oa.grp v w r]) (fun _ => su_nonneg fun _ => bi_nonneg _) (fun _ => su_nonneg fun _ => bi_nonneg _) (ea_nonneg _) (ea_nonneg _)
  have z := terms_sum (IV D sb sa) ob oa (gb_lt sb) h.ga_lt (off_lt D sb sa)
  rw [s1] at z
  have z := (congrArg (· ≤ _) (congrArg (· + _) (congrArg (_ + ·) s2))).mp z
  unfold PB PA VL VR OA
  have e : Q4 (NQ D sb sa) = Q4 fun v w s t => ne v w * (ne s t * PS (IV D sb sa) (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) v s w t) := rfl
  rw [← e] at z
  have t2 : (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * (edgeVal (fun x y => LB D sb y x) (fun x y => LA D sa y x) (HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa))
      (fun q => pos (-dev (ga sa) a (pl (gb sb q) 1))) (fun p => pos (-dev (gb sb) b (pl (ga sa p) 2))) q p + 4 * (lf (LA D sa) p * rg (LB D sb) q))) ≤
      4 * (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) q p) -
      (su fun q => lf (LB D sb) q * (2 * (eb (OR (gb sb) (ga sa) (off D sb sa)) q * (eb (OR (gb sb) (ga sa) (off D sb sa)) q - 1)) + 4 * (eb (OR (gb sb) (ga sa) (off D sb sa)) q * pos (-dev (ga sa) a (pl (gb sb q) 1))))) -
      su fun p => lf (LA D sa) p * (4 * (ea (OR (gb sb) (ga sa) (off D sb sa)) p * pos (-dev (gb sb) b (pl (ga sa p) 2)))) := t2
  omega
end
end BookCrossing.Stable
