import BookCrossing.Quad.Close
import BookCrossing.Quad.Words
/-!
# The number of crossings and everything that is left over

`Close.total_eq` compares the number of crossings of a drawing close to the construction with the number of crossings of the construction. The wrong edges between opposite groups count with their values `GL` and `GR`.
On the left side there is also everything that a drawing costs beyond that (`slack`): pairs of vertices of one group whose words are not balanced, and additional crossings between neighbouring groups.
The remaining terms (`over`, `DX`) are bounded by a constant if there are few wrong edges between opposite groups, and they vanish if there is at most one of each type.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-! ## One pair of vertices of a group -/
/-- What a pair of vertices of one group costs. The opposite group has `t` vertices too few, `x` and `y` are the numbers of wrong edges to the neighbouring groups that fill the gap, `E` and `F` are the numbers of wrong edges to the opposite group. -/
def cost (t x y E F : Int) : Int :=
  2 * ((-t + x + y) * (-t + x + y + 1)) - 2 * (pos (y - t) * (pos (y - t) + 1)) - 2 * (pos (x - t) * (pos (x - t) + 1)) + 4 * (E * pos (t - y)) + 4 * (F * pos (t - x))
theorem pos_sub_rev (x y : Int) : pos (x - y) = x - y + pos (y - x) := by unfold pos; split <;> split <;> omega
theorem cost_eq (t x y E F : Int) : 2 * ((-t + x + y) * (-t + x + y + 1)) = cost t x y E F + 4 * (E * y) + 4 * (F * x) - 4 * (E * t) - 4 * (F * t)
    - (4 * (E * pos (y - t)) - 2 * (pos (y - t) * (pos (y - t) + 1))) - (4 * (F * pos (x - t)) - 2 * (pos (x - t) * (pos (x - t) + 1))) := by
  unfold cost
  rw [pos_sub_rev t y, pos_sub_rev t x]; grind
theorem gap {x y t : Int} (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * (pos (y - t) * (pos (y - t) + 1)) + 2 * (pos (x - t) * (pos (x - t) + 1)) ≤ 2 * ((-t + x + y) * (-t + x + y + 1)) := by
  have p0 := pos_nonneg (y - t)
  have p1 := pos_nonneg (x - t)
  rcases (by omega : (pos (y - t) = 0 ∧ pos (x - t) = 0) ∨ (0 < pos (y - t) ∨ 0 < pos (x - t))) with g | g
  · rw [g.1, g.2]
    have := mul_succ_nonneg (-t + x + y); omega
  · have h : pos (y - t) + pos (x - t) ≤ -t + x + y := by
      have q1 : pos (y - t) = 0 ∨ pos (y - t) = y - t := by unfold pos; split <;> omega
      have q2 : pos (x - t) = 0 ∨ pos (x - t) = x - t := by unfold pos; split <;> omega
      omega
    have h1 := Int.mul_le_mul h (by omega : pos (y - t) + pos (x - t) + 1 ≤ -t + x + y + 1) (by omega) (by omega)
    have h2 := Int.mul_nonneg p0 p1
    grind
theorem cost_nonneg {t x y E F : Int} (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) (hE : 0 ≤ E) (hF : 0 ≤ F) : 0 ≤ cost t x y E F := by
  have g := gap ht hx hy
  have e := Int.mul_nonneg hE (pos_nonneg (t - y))
  have f := Int.mul_nonneg hF (pos_nonneg (t - x))
  unfold cost; omega

/-! ## The errors -/
section
variable {n : Nat}
/-- the error because of vertices with several wrong edges -/
def over (R : Fin n → Fin n → Bool) (E Y : Fin n → Int) : Int := su fun w => su fun v => bi (R v w) * (4 * (E v * Y w) - 2 * (Y w * (Y w + 1)))
/-- no error if there is at most one wrong edge at every vertex -/
theorem over_one {R : Fin n → Fin n → Bool} {E Y : Fin n → Int} (hE : ∀ v, E v ≤ 1) (hY : ∀ v, 0 ≤ Y v) : over R E Y ≤ 0 := by
  have h : over R E Y ≤ su fun w => su fun v => bi (R v w) * 0 := su_le fun w => su_le fun v => bi_mul_le fun _ => by
    have h1 := Int.mul_le_mul_of_nonneg_right (hE v) (hY w)
    rcases (by have := hY w; omega : Y w = 0 ∨ 1 ≤ Y w) with r | r
    · rw [r]; omega
    · have := Int.mul_le_mul_of_nonneg_right r (hY w)
      grind
  refine Int.le_trans h (Int.le_of_eq ?_)
  exact su_zero fun w => su_zero fun v => Int.mul_zero _

/-- The error is bounded by a constant if there are at most `C` wrong edges: `Y w` edges to a neighbouring group at `w` save at most `E v` crossings each for every `v` before `w`, but cost something for all `v` before `w`. -/
theorem over_few {J : Fin n → Nat} {R : Fin n → Fin n → Bool} (o : Ord J R) (hJ : ∀ w, J w < 3) {E Y : Fin n → Int} (hE : ∀ v, 0 ≤ E v) (hY : ∀ v, 0 ≤ Y v) {C : Int} (hC : su E ≤ C) :
    over R E Y ≤ 6 * ((2 * C + 1) * (C * C)) := by
  have C0 : 0 ≤ C := Int.le_trans (su_nonneg hE) hC
  have k : ∀ w, (su fun v => bi (R v w) * (4 * (E v * Y w) - 2 * (Y w * (Y w + 1)))) ≤ bi (decide (lf R w ≤ C)) * (2 * (C * C)) := by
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
    by_cases g : l ≤ C
    · rw [bi_true (decide_eq_true g), Int.one_mul]
      have b1 := Int.mul_le_mul_of_nonneg_left a1 y0
      have b2 := Int.mul_le_mul_of_nonneg_left a2 y0
      rcases (by omega : l = 0 ∨ 1 ≤ l) with r | r
      · rw [r, Int.mul_zero, Int.mul_zero] at b2
        rw [r, Int.mul_zero]
        have := mul_self_nonneg C; omega
      · have b3 := Int.mul_le_mul_of_nonneg_left r (Int.mul_nonneg y0 (by omega : 0 ≤ y + 1))
        have b4 := mul_self_nonneg (y - C)
        grind
    · rw [bi_false (decide_eq_false g), Int.zero_mul]
      rcases (by omega : y = 0 ∨ 1 ≤ y) with r | r
      · rw [r]; omega
      · have b1 := Int.mul_le_mul_of_nonneg_left a1 y0
        have b2 := Int.mul_le_mul_of_nonneg_left (by omega : C ≤ l) y0
        have b3 := Int.mul_nonneg (Int.mul_nonneg y0 (by omega : 0 ≤ y - 1)) l0
        grind
  refine Int.le_trans (su_le k) ?_
  rw [su_smul']
  have h1 := Int.mul_le_mul_of_nonneg_right (few_before o hJ C0) (by have := mul_self_nonneg C; omega : 0 ≤ 2 * (C * C))
  grind

/-! ## All pairs of vertices of a part -/
theorem pair_total {R : Fin n → Fin n → Bool} (e x y E F : Fin n → Int) (he : ∀ v w, R v w = true → e v = e w) :
    (su fun v => su fun w => bi (R v w) * (2 * ((e v + x v + y w) * (e v + x v + y w + 1)))) =
      (su fun v => su fun w => bi (R v w) * cost (-e v) (x v) (y w) (E v) (F w)) + 4 * (su fun v => E v * su fun w => bi (R v w) * y w) + 4 * (su fun w => F w * su fun v => bi (R v w) * x v)
        - 4 * (su fun v => rg R v * (E v * -e v)) - 4 * (su fun w => lf R w * (F w * -e w)) - over R E (fun w => pos (y w + e w)) - over (fun v w => R w v) F (fun v => pos (x v + e v)) := by
  have e1 : (su fun v => rg R v * (E v * -e v)) = su fun v => su fun w => bi (R v w) * (E v * -e v) := su_congr fun v => (su_smul' _ _).symm
  have e2 : (su fun w => lf R w * (F w * -e w)) = su fun v => su fun w => bi (R v w) * (F w * -e w) := by
    rw [su_comm fun v w => bi (R v w) * (F w * -e w)]; exact su_congr fun v => (su_smul' _ _).symm
  have e3 : (su fun v => E v * su fun w => bi (R v w) * y w) = su fun v => su fun w => bi (R v w) * (E v * y w) :=
    su_congr fun v => by rw [← su_smul]; exact su_congr fun w => Int.mul_left_comm _ _ _
  have e4 : (su fun w => F w * su fun v => bi (R v w) * x v) = su fun v => su fun w => bi (R v w) * (F w * x v) := by
    rw [su_comm fun v w => bi (R v w) * (F w * x v)]
    exact su_congr fun v => by rw [← su_smul]; exact su_congr fun w => Int.mul_left_comm _ _ _
  have e5 : over R E (fun w => pos (y w + e w)) = su fun v => su fun w => bi (R v w) * (4 * (E v * pos (y w + e w)) - 2 * (pos (y w + e w) * (pos (y w + e w) + 1))) :=
    su_comm fun w v => bi (R v w) * (4 * (E v * pos (y w + e w)) - 2 * (pos (y w + e w) * (pos (y w + e w) + 1)))
  have e6 : over (fun v w => R w v) F (fun v => pos (x v + e v)) = su fun v => su fun w => bi (R v w) * (4 * (F w * pos (x v + e v)) - 2 * (pos (x v + e v) * (pos (x v + e v) + 1))) := rfl
  rw [e1, e2, e3, e4, e5, e6, ← su_smul, ← su_smul, ← su_smul, ← su_smul, ← su_add, ← su_add, ← su_sub, ← su_sub, ← su_sub, ← su_sub]
  refine su_congr fun v => ?_
  rw [← su_smul, ← su_smul, ← su_smul, ← su_smul, ← su_add, ← su_add, ← su_sub, ← su_sub, ← su_sub, ← su_sub]
  refine su_congr fun w => ?_
  have h : bi (R v w) * (2 * ((e v + x v + y w) * (e v + x v + y w + 1))) = bi (R v w) * (cost (-e v) (x v) (y w) (E v) (F w) + 4 * (E v * y w) + 4 * (F w * x v) - 4 * (E v * -e v) - 4 * (F w * -e w)
      - (4 * (E v * pos (y w + e w)) - 2 * (pos (y w + e w) * (pos (y w + e w) + 1))) - (4 * (F w * pos (x v + e v)) - 2 * (pos (x v + e v) * (pos (x v + e v) + 1)))) :=
    bi_mul_congr fun r => by
      have k := cost_eq (-e v) (x v) (y w) (E v) (F w)
      rw [Int.neg_neg, Int.sub_neg, Int.sub_neg] at k
      rw [← he v w r]; exact k
  rw [h]; grind
end

/-! ## The value of an edge -/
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
end

section
variable {m n L a b : Nat} (a b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat)
/-- the value of a wrong edge between opposite groups with `f = 2` -/
def GL : Fin n → Fin m → Int :=
  gval (LB D sb) (LA D sa) (HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (fun q => -dev (ga sa) a (pl (gb sb q) 1)) (fun p => -dev (gb sb) b (pl (ga sa p) 2))
/-- the value of a wrong edge between opposite groups with `f = 1` -/
def GR : Fin n → Fin m → Int :=
  gval (fun x y => LB D sb y x) (fun x y => LA D sa y x) (HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (fun q => -dev (ga sa) a (pl (gb sb q) 1)) (fun p => -dev (gb sb) b (pl (ga sa p) 2))
/-- what a pair of vertices of the second part costs -/
def KB (v w : Fin n) : Int :=
  cost (-dev (ga sa) a (pl (gb sb v) 1)) (rho (gb sb) (ga sa) (off D sb sa) v) (lam (gb sb) (ga sa) (off D sb sa) w) (eb (OL (gb sb) (ga sa) (off D sb sa)) v) (eb (OR (gb sb) (ga sa) (off D sb sa)) w) +
    others a (gs (WB D sb sa v w) 0) (gs (WB D sb sa v w) 2)
/-- what a pair of vertices of the first part costs -/
def KA (s t : Fin m) : Int :=
  cost (-dev (gb sb) b (pl (ga sa s) 2)) (mu (gb sb) (ga sa) (off D sb sa) s) (sig (gb sb) (ga sa) (off D sb sa) t) (ea (OL (gb sb) (ga sa) (off D sb sa)) s) (ea (OR (gb sb) (ga sa) (off D sb sa)) t) +
    others b (gs (WA D sb sa s t) 0) (gs (WA D sb sa s t) 1)
/-- everything that is left over -/
def slack : Int :=
  ((su fun v => su fun w => bi (LB D sb v w) * KB a D sb sa v w) + su fun s => su fun t => bi (LA D sa s t) * KA b D sb sa s t) +
    (4 * Q4 (fun v w s t => bi (SR D sb sa v w s t)) + 4 * Q4 fun v w s t => bi (SL D sb sa v w s t))
/-- the errors because of vertices with several wrong edges -/
def errors : Int :=
  (over (LB D sb) (eb (OL (gb sb) (ga sa) (off D sb sa))) (fun w => pos (lam (gb sb) (ga sa) (off D sb sa) w + dev (ga sa) a (pl (gb sb w) 1))) +
    over (fun v w => LB D sb w v) (eb (OR (gb sb) (ga sa) (off D sb sa))) (fun v => pos (rho (gb sb) (ga sa) (off D sb sa) v + dev (ga sa) a (pl (gb sb v) 1)))) +
  (over (LA D sa) (ea (OL (gb sb) (ga sa) (off D sb sa))) (fun t => pos (sig (gb sb) (ga sa) (off D sb sa) t + dev (gb sb) b (pl (ga sa t) 2))) +
    over (fun s t => LA D sa t s) (ea (OR (gb sb) (ga sa) (off D sb sa))) (fun s => pos (mu (gb sb) (ga sa) (off D sb sa) s + dev (gb sb) b (pl (ga sa s) 2))))
end

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- the numbers in the total -/
theorem total_num {c nb na SB SA Q DP S DX Zb Za Ob Oa Cb Ca Xl Xr Yl Yr Rl Rr Tl Tr Hl Hr Vl Vr e1 e2 e3 e4 h2 g2 Ta Tb : Int}
    (h1 : 2 * SB + 2 * SA + 4 * Q + 2 * DP + S ≤ 4 * c + 4 * (nb * na) + 4 * DX) (wb : 2 * SB = nb * (2 * Ta) + Zb + Ob) (wa : 2 * SA = na * (2 * Tb) + Za + Oa)
    (pb : Zb = Cb + 4 * Xl + 4 * Xr - 4 * Rl - 4 * Rr - e1 - e2) (pa : Za = Ca + 4 * Yl + 4 * Yr - 4 * Tl - 4 * Tr - e3 - e4)
    (z : Hl - Xl - Yl + (Hr - Xr - Yr) ≤ Q) (vl : Vl = Hl - Rl - Tl) (vr : Vr = Hr - Rr - Tr) (h8 : 2 * nb = Tb + h2) (h9 : 2 * na = Ta + g2) :
    Ta * Tb + (4 * Vl + 4 * Vr) + (Cb + Ob + (Ca + Oa) + S) + 2 * DP ≤ 4 * c + 4 * DX + g2 * h2 + (e1 + e2 + (e3 + e4)) := by
  have r1 : nb * (2 * Ta) = 2 * nb * Ta := by grind
  have r2 : na * (2 * Tb) = 2 * na * Tb := by grind
  have r3 : 4 * (nb * na) = 2 * nb * (2 * na) := by grind
  rw [r1, h8] at wb
  rw [r2, h9] at wa
  rw [r3, h8, h9] at h1
  have r4 : (Tb + h2) * Ta + (Ta + g2) * Tb - (Tb + h2) * (Ta + g2) = Ta * Tb - g2 * h2 := by grind
  omega

/-- **The number of crossings of a drawing close to the construction.** -/
theorem Close.total_eq (h : Close L a b D sb sa) (hI : ∀ q p, IV D sb sa q p = false) :
    tri a (3 * a - m) * tri b (3 * b - n) + (4 * (su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * GL a b D sb sa q p) + 4 * (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * GR a b D sb sa q p))
      + slack a b D sb sa + 2 * Q4 (fun v w s t => bi (DP D sb sa v s w t)) ≤
      4 * crossings D + 4 * Q4 (fun v w s t => bi (DX D sb sa v s w t)) + (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) + errors a b D sb sa := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have c1 := collectQ h.rb h.ra h.obb h.oaa h.oba h.oab
  have s1 := type_split (Rb := LB D sb) (Ra := LA D sa) (OL (gb sb) (ga sa) (off D sb sa)) (HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (lam (gb sb) (ga sa) (off D sb sa)) (sig (gb sb) (ga sa) (off D sb sa))
  have s2 := type_split (Rb := fun x y => LB D sb y x) (Ra := fun x y => LA D sa y x) (OR (gb sb) (ga sa) (off D sb sa)) (HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (rho (gb sb) (ga sa) (off D sb sa)) (mu (gb sb) (ga sa) (off D sb sa))
  have p1 := pair_total (R := LB D sb) (fun v => dev (ga sa) a (pl (gb sb v) 1)) (rho (gb sb) (ga sa) (off D sb sa)) (lam (gb sb) (ga sa) (off D sb sa)) (eb (OL (gb sb) (ga sa) (off D sb sa))) (eb (OR (gb sb) (ga sa) (off D sb sa))) fun v w r => by rw [ob.grp v w r]
  have p2 := pair_total (R := LA D sa) (fun s => dev (gb sb) b (pl (ga sa s) 2)) (mu (gb sb) (ga sa) (off D sb sa)) (sig (gb sb) (ga sa) (off D sb sa)) (ea (OL (gb sb) (ga sa) (off D sb sa))) (ea (OR (gb sb) (ga sa) (off D sb sa))) fun v w r => by rw [oa.grp v w r]
  have z := terms_sum (IV D sb sa) ob oa (gb_lt sb) h.ga_lt (off_lt D sb sa)
  have z0 : (su fun q => su fun p => bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p) = 0 := su_zero fun q => su_zero fun p => by rw [hI, bi_false rfl, Int.zero_mul]
  rw [s1, z0, Int.add_zero] at z
  have z := (congrArg (· ≤ _) (congrArg (_ + ·) s2)).mp z
  have e : Q4 (NQ D sb sa) = Q4 fun v w s t => ne v w * (ne s t * PS (IV D sb sa) (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) v s w t) := rfl
  rw [← e] at z
  have k := total_num (DP := Q4 fun v w s t => bi (DP D sb sa v s w t)) (S := 4 * Q4 (fun v w s t => bi (SR D sb sa v w s t)) + 4 * Q4 fun v w s t => bi (SL D sb sa v w s t))
    (by rw [← Int.add_assoc]; exact Int.le_trans (Int.le_add_of_nonneg_right (Int.mul_nonneg (by decide) (ex_nonneg (D := D) (sb := sb) (sa := sa)))) c1) (words_b_eq h.ga_lt ob a) (words_a_eq h.ga_lt oa b) p1 p2 z
    (gval_sum (OL (gb sb) (ga sa) (off D sb sa)) (LB D sb) (LA D sa) (HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (fun q => -dev (ga sa) a (pl (gb sb q) 1)) fun p => -dev (gb sb) b (pl (ga sa p) 2))
    (gval_sum (OR (gb sb) (ga sa) (off D sb sa)) (fun x y => LB D sb y x) (fun x y => LA D sa y x) (HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (fun q => -dev (ga sa) a (pl (gb sb q) 1)) fun p => -dev (gb sb) b (pl (ga sa p) 2))
    (pairs_eq ob (gb_lt sb)) (pairs_eq oa h.ga_lt)
  have eB : (su fun v => su fun w => bi (LB D sb v w) * KB a D sb sa v w) = (su fun v => su fun w => bi (LB D sb v w) *
      cost (-dev (ga sa) a (pl (gb sb v) 1)) (rho (gb sb) (ga sa) (off D sb sa) v) (lam (gb sb) (ga sa) (off D sb sa) w) (eb (OL (gb sb) (ga sa) (off D sb sa)) v) (eb (OR (gb sb) (ga sa) (off D sb sa)) w)) +
      su fun v => su fun w => bi (LB D sb v w) * others a (gs (WB D sb sa v w) 0) (gs (WB D sb sa v w) 2) := by
    rw [← su_add]; refine su_congr fun v => ?_
    rw [← su_add]; exact su_congr fun w => by rw [← Int.mul_add]; rfl
  have eA : (su fun s => su fun t => bi (LA D sa s t) * KA b D sb sa s t) = (su fun s => su fun t => bi (LA D sa s t) *
      cost (-dev (gb sb) b (pl (ga sa s) 2)) (mu (gb sb) (ga sa) (off D sb sa) s) (sig (gb sb) (ga sa) (off D sb sa) t) (ea (OL (gb sb) (ga sa) (off D sb sa)) s) (ea (OR (gb sb) (ga sa) (off D sb sa)) t)) +
      su fun s => su fun t => bi (LA D sa s t) * others b (gs (WA D sb sa s t) 0) (gs (WA D sb sa s t) 1) := by
    rw [← su_add]; refine su_congr fun v => ?_
    rw [← su_add]; exact su_congr fun w => by rw [← Int.mul_add]; rfl
  unfold slack errors
  rw [eB, eA]
  exact k

theorem kb_nonneg (hX : excess (ga sa) a = 0) (v w : Fin n) : 0 ≤ KB a D sb sa v w :=
  Int.add_nonneg (cost_nonneg (by have := dev_neg hX (pl_lt (gb sb v) 1); omega) (su_nonneg fun _ => bi_nonneg _) (su_nonneg fun _ => bi_nonneg _) (eb_nonneg _ _) (eb_nonneg _ _)) (others_nonneg _ _ _)
theorem ka_nonneg (hY : excess (gb sb) b = 0) (s t : Fin m) : 0 ≤ KA b D sb sa s t :=
  Int.add_nonneg (cost_nonneg (by have := dev_neg hY (pl_lt (ga sa s) 2); omega) (su_nonneg fun _ => bi_nonneg _) (su_nonneg fun _ => bi_nonneg _) (ea_nonneg _ _) (ea_nonneg _ _)) (others_nonneg _ _ _)
/-- the four parts of `slack` -/
theorem slack_parts (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0) :
    0 ≤ (su fun v => su fun w => bi (LB D sb v w) * KB a D sb sa v w) ∧ 0 ≤ (su fun s => su fun t => bi (LA D sa s t) * KA b D sb sa s t) ∧
      0 ≤ Q4 (fun v w s t => bi (SR D sb sa v w s t)) ∧ 0 ≤ Q4 fun v w s t => bi (SL D sb sa v w s t) :=
  ⟨su_nonneg fun _ => su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (kb_nonneg hX _ _), su_nonneg fun _ => su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (ka_nonneg hY _ _),
    su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _, su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _⟩
theorem slack_nonneg (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0) : 0 ≤ slack a b D sb sa := by
  have := slack_parts (D := D) hX hY
  unfold slack; omega

/-- the constant for `C` wrong edges -/
def KC (C : Int) : Int := 24 * ((2 * C + 1) * (C * C)) + 4 * (C * C) + 8
theorem KC_pos {C : Int} (hC : 0 ≤ C) : 8 ≤ KC C := by
  have := Int.mul_nonneg (by omega : 0 ≤ 2 * C + 1) (mul_self_nonneg C)
  have := mul_self_nonneg C
  unfold KC; omega

/-- **The number of crossings if there are few wrong edges**, up to a constant. -/
theorem Close.total_few (h : Close L a b D sb sa) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0) {C : Int} (hM : MM D sb sa ≤ C) (hI : ∀ q p, IV D sb sa q p = false) :
    tri a (3 * a - m) * tri b (3 * b - n) + (4 * (su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * GL a b D sb sa q p) + 4 * (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * GR a b D sb sa q p)) + slack a b D sb sa + 4 ≤
      4 * crossings D + KC C := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have t := h.total_eq hI
  have MM' : MM D sb sa = su (eb (OL (gb sb) (ga sa) (off D sb sa))) + su (eb (OR (gb sb) (ga sa) (off D sb sa))) := ct_types.symm
  have M1 : 0 ≤ su (eb (OL (gb sb) (ga sa) (off D sb sa))) := su_nonneg (eb_nonneg _)
  have M2 : 0 ≤ su (eb (OR (gb sb) (ga sa) (off D sb sa))) := su_nonneg (eb_nonneg _)
  have r1 := over_few ob (gb_lt sb) (eb_nonneg (OL (gb sb) (ga sa) (off D sb sa))) (Y := fun w => pos (lam (gb sb) (ga sa) (off D sb sa) w + dev (ga sa) a (pl (gb sb w) 1))) (fun _ => pos_nonneg _) (C := C) (by omega)
  have r2 := over_few ob.rev (gb_lt sb) (eb_nonneg (OR (gb sb) (ga sa) (off D sb sa))) (Y := fun v => pos (rho (gb sb) (ga sa) (off D sb sa) v + dev (ga sa) a (pl (gb sb v) 1))) (fun _ => pos_nonneg _) (C := C) (by omega)
  have r3 := over_few oa h.ga_lt (ea_nonneg (OL (gb sb) (ga sa) (off D sb sa))) (Y := fun t => pos (sig (gb sb) (ga sa) (off D sb sa) t + dev (gb sb) b (pl (ga sa t) 2))) (fun _ => pos_nonneg _) (C := C) (by rw [ea_eb]; omega)
  have r4 := over_few oa.rev h.ga_lt (ea_nonneg (OR (gb sb) (ga sa) (off D sb sa))) (Y := fun s => pos (mu (gb sb) (ga sa) (off D sb sa) s + dev (gb sb) b (pl (ga sa s) 2))) (fun _ => pos_nonneg _) (C := C) (by rw [ea_eb]; omega)
  have e := sqd_two h.ga_lt hX hm2
  have f := sqd_two (gb_lt sb) hY hn2
  have g : (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) ≤ 2 * 2 := Int.mul_le_mul e.2 f.2 f.1 (by omega)
  have d1 := dx_le (D := D) (sb := sb) (sa := sa)
  have d2 := Int.mul_le_mul hM hM (by omega) (by omega)
  have d3 : 0 ≤ Q4 fun v w s t => bi (DP D sb sa v s w t) := su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
  unfold errors at t
  unfold KC
  omega
end
end BookCrossing.Stable
