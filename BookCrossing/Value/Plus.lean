import BookCrossing.Value.Lower
/-!
# The lower bound with everything that is left over

`NearAny.plus` is `NearAny.star` with two more sums: what the words of the pairs cost beyond the loss at the neighbouring edges.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- `x (x + 1)` for the positive part of `x` -/
def posq (x : Int) : Int := pos x * pos x + pos x
theorem posq_nonneg (x : Int) : 0 ≤ posq x := by have := pos_nonneg x; have := mul_self_nonneg (pos x); unfold posq; omega

section
variable {m n L a b : Nat} (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat)
/-- the surplus of the pair `v, w` -/
def GB (a : Nat) (v w : Fin n) : Int :=
  (su fun s => su fun t => CB D sb sa v w s t) - tri a (3 * a - m) - posq (rho (gb sb) (ga sa) (off D sb sa) v - tb sb sa a v) - posq (lam (gb sb) (ga sa) (off D sb sa) w - tb sb sa a w)
def GA (b : Nat) (s t : Fin m) : Int :=
  (su fun v => su fun w => CA D sb sa v w s t) - tri b (3 * b - n) - posq (mu (gb sb) (ga sa) (off D sb sa) s - ta sb sa b s) - posq (sig (gb sb) (ga sa) (off D sb sa) t - ta sb sa b t)

variable {D sb sa}
theorem NearAny.gb_nonneg (h : NearAny L a b D sb sa) (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 2) (xa : excess (ga sa) a = 0) {v w : Fin n} (r : LB D sb v w = true) : 0 ≤ GB D sb sa a v w := by
  have k := word_T hm hm2 (WB D sb sa v w) (fun s => pl_lt _ _) (by decide : 1 < 3)
  rw [wB_count h.ga_lt (ord_b h.rb) r] at k
  have e : rho (gb sb) (ga sa) (off D sb sa) v + gs (ga sa) (pl (gb sb v) 1) + lam (gb sb) (ga sa) (off D sb sa) w - a = rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w - tb sb sa a v := by unfold tb sl; omega
  rw [e] at k
  have p := pos_two (x := rho (gb sb) (ga sa) (off D sb sa) v) (y := lam (gb sb) (ga sa) (off D sb sa) w) (t := tb sb sa a v) (su_nonneg fun _ => bi_nonneg _) (su_nonneg fun _ => bi_nonneg _) (sl_nonneg xa (pl_lt _ _))
  have k : _ ≤ su fun s => su fun t => CB D sb sa v w s t := k
  unfold GB posq
  rw [← tb_grp (ord_b h.rb) a v w r]; omega
theorem NearAny.ga_nonneg (h : NearAny L a b D sb sa) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (xb : excess (gb sb) b = 0) {s t : Fin m} (r : LA D sa s t = true) : 0 ≤ GA D sb sa b s t := by
  have k := word_T hn hn2 (WA D sb sa s t) (fun s => pl_lt _ _) (by decide : 2 < 3)
  rw [wA_count h.ga_lt (ord_a h.ra) r] at k
  have e : sig (gb sb) (ga sa) (off D sb sa) t + gs (gb sb) (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s - b = mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t - ta sb sa b s := by unfold ta sl; omega
  rw [e] at k
  have p := pos_two (x := mu (gb sb) (ga sa) (off D sb sa) s) (y := sig (gb sb) (ga sa) (off D sb sa) t) (t := ta sb sa b s) (su_nonneg fun _ => bi_nonneg _) (su_nonneg fun _ => bi_nonneg _) (sl_nonneg xb (pl_lt _ _))
  have k : _ ≤ su fun v => su fun w => CA D sb sa v w s t := k
  unfold GA posq
  rw [← ta_grp (ord_a h.ra) b s t r]; omega

/-- the sum of all pairs, split into its parts -/
theorem pairs_split {n : Nat} {R : Fin n → Fin n → Bool} (S : Fin n → Fin n → Int) (T : Int) (X Y : Fin n → Int) :
    (su fun v => su fun w => bi (R v w) * S v w) = (su fun v => su fun w => bi (R v w)) * T + (su fun v => rg R v * X v) + (su fun w => lf R w * Y w) + su fun v => su fun w => bi (R v w) * (S v w - T - X v - Y w) := by
  have e1 : (su fun v => rg R v * X v) = su fun v => su fun w => bi (R v w) * X v := su_congr fun v => (su_smul' _ _).symm
  have e2 : (su fun w => lf R w * Y w) = su fun v => su fun w => bi (R v w) * Y w := by
    rw [su_comm fun v w => bi (R v w) * Y w]; exact su_congr fun w => (su_smul' _ _).symm
  rw [e1, e2, ← su_smul', ← su_add, ← su_add, ← su_add]
  refine su_congr fun v => ?_
  rw [← su_smul', ← su_add, ← su_add, ← su_add]
  exact su_congr fun w => by grind

theorem NearAny.plus (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (ha : 100 ≤ a) (hb : 100 ≤ b) :
    tri a (3 * a - m) * tri b (3 * b - n) - (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) + 4 * Q4 (SZ D sb sa)
      + 4 * (sumL D sb sa + sumR D sb sa - capBL D sb sa a - capBR D sb sa a - capAL D sb sa b - capAR D sb sa b)
      + 2 * (su fun v => su fun w => bi (LB D sb v w) * GB D sb sa a v w) + 2 * (su fun s => su fun t => bi (LA D sa s t) * GA D sb sa b s t) ≤
      4 * crossings D + 2 * sumK D sb sa + 2 * errB D sb sa + 2 * errA D sb sa := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have c1 := collect2 h.rb h.ra h.obb h.oaa h.oba h.oab
  have w1 := pairs_split (R := LB D sb) (fun v w => su fun s => su fun t => CB D sb sa v w s t) (tri a (3 * a - m)) (fun v => posq (rho (gb sb) (ga sa) (off D sb sa) v - tb sb sa a v)) (fun w => posq (lam (gb sb) (ga sa) (off D sb sa) w - tb sb sa a w))
  have w2 := pairs_split (R := LA D sa) (fun s t => su fun v => su fun w => CA D sb sa v w s t) (tri b (3 * b - n)) (fun s => posq (mu (gb sb) (ga sa) (off D sb sa) s - ta sb sa b s)) (fun t => posq (sig (gb sb) (ga sa) (off D sb sa) t - ta sb sa b t))
  have p1 := pairs_eq ob (gb_lt sb) (b := b)
  have p2 := pairs_eq oa h.ga_lt (b := a)
  have s1 := type_split (Rb := LB D sb) (Ra := LA D sa) (OL (gb sb) (ga sa) (off D sb sa)) (HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (lam (gb sb) (ga sa) (off D sb sa)) (sig (gb sb) (ga sa) (off D sb sa))
  have s2 := type_split (Rb := fun x y => LB D sb y x) (Ra := fun x y => LA D sa y x) (OR (gb sb) (ga sa) (off D sb sa)) (HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (rho (gb sb) (ga sa) (off D sb sa)) (mu (gb sb) (ga sa) (off D sb sa))
  have z := terms_sum (IV D sb sa) ob oa (gb_lt sb) h.ga_lt (off_lt D sb sa) fun q p r => h.swap hm hn hL ha hb q p r
  rw [s1] at z
  have z := (congrArg (· ≤ _) (congrArg (_ + ·) s2)).mp z
  have e : Q4 (NQ D sb sa) = Q4 fun v w s t => ne v w * (ne s t * PS (IV D sb sa) (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) v s w t) := rfl
  rw [← e] at z
  have l1 := half_sum (R := LB D sb) (eb (OL (gb sb) (ga sa) (off D sb sa))) (lam (gb sb) (ga sa) (off D sb sa)) (fun w => pos (lam (gb sb) (ga sa) (off D sb sa) w - tb sb sa a w)) (eb_nonneg _) fun w => pos_nonneg _
  have l2 := half_sum (R := fun x y => LB D sb y x) (eb (OR (gb sb) (ga sa) (off D sb sa))) (rho (gb sb) (ga sa) (off D sb sa)) (fun w => pos (rho (gb sb) (ga sa) (off D sb sa) w - tb sb sa a w)) (eb_nonneg _) fun w => pos_nonneg _
  have l3 := half_sum (R := LA D sa) (ea (OL (gb sb) (ga sa) (off D sb sa))) (sig (gb sb) (ga sa) (off D sb sa)) (fun w => pos (sig (gb sb) (ga sa) (off D sb sa) w - ta sb sa b w)) (ea_nonneg _) fun w => pos_nonneg _
  have l4 := half_sum (R := fun x y => LA D sa y x) (ea (OR (gb sb) (ga sa) (off D sb sa))) (mu (gb sb) (ga sa) (off D sb sa)) (fun w => pos (mu (gb sb) (ga sa) (off D sb sa) w - ta sb sa b w)) (ea_nonneg _) fun w => pos_nonneg _
  have r1 : ∀ v, lf (fun x y => LB D sb y x) v = rg (LB D sb) v := fun _ => rfl
  have r2 : ∀ v, lf (fun x y => LA D sa y x) v = rg (LA D sa) v := fun _ => rfl
  simp only [r1] at l2
  simp only [r2] at l4
  unfold sumK sumL sumR capBL capBR capAL capAR errB errA err GA GB
  have p1 : 2 * (su fun v => su fun w => bi (LB D sb v w)) = tri b (3 * b - n) + (sqd (gb sb) b - (3 * b - n)) := p1
  have p2 : 2 * (su fun v => su fun w => bi (LA D sa v w)) = tri a (3 * a - m) + (sqd (ga sa) a - (3 * a - m)) := p2
  unfold NB NA at c1
  unfold posq at w1 w2 ⊢
  generalize sqd (gb sb) b - (3 * b - n) = h2 at *
  generalize sqd (ga sa) a - (3 * a - m) = e2 at *
  generalize tri a (3 * a - m) = Ta at *
  generalize tri b (3 * b - n) = Tb at *
  generalize (su fun v => su fun w => bi (LB D sb v w)) = NB' at *
  generalize (su fun v => su fun w => bi (LA D sa v w)) = NA' at *
  have q1 : 2 * (NB' * Ta) = (Tb + h2) * Ta := by rw [← p1]; grind
  have q2 : 2 * (NA' * Tb) = (Ta + e2) * Tb := by rw [← p2]; grind
  have q3 : 4 * (NB' * NA') = (Tb + h2) * (Ta + e2) := by rw [← p1, ← p2]; grind
  have q4 : (Tb + h2) * Ta + (Ta + e2) * Tb - (Tb + h2) * (Ta + e2) = Ta * Tb - e2 * h2 := by grind
  omega
end
end BookCrossing.Stable
