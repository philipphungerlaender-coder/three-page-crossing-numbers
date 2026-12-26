import BookCrossing.Value.Size
/-!
# The lower bound with exact words, bonus and slack

`NearAny.star` collects everything: the sharper local inequality, the words of all pairs, and the loss at the neighbouring edges. Nothing of the order of a constant is lost, apart from the terms `err` and `KP`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- how much the group `j` is smaller than `a` -/
def sl {m : Nat} (I : Fin m → Nat) (a j : Nat) : Int := a - gs I j
theorem sl_dev {m : Nat} (I : Fin m → Nat) (a j : Nat) : sl I a j = -dev I a j := by unfold sl dev; omega
theorem sl_nonneg {m a : Nat} {I : Fin m → Nat} (h : excess I a = 0) {j : Nat} (hj : j < 3) : 0 ≤ sl I a j := by
  have h1 := pos_nonneg (dev I a 0)
  have h2 := pos_nonneg (dev I a 1)
  have h3 := pos_nonneg (dev I a 2)
  have k1 := le_pos (dev I a 0)
  have k2 := le_pos (dev I a 1)
  have k3 := le_pos (dev I a 2)
  unfold excess at h
  rw [sl_dev]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega
theorem sl_sum {m : Nat} {I : Fin m → Nat} (hI : ∀ s, I s < 3) (a : Nat) : sl I a 0 + sl I a 1 + sl I a 2 = 3 * a - m := by
  have := size_sum hI; unfold sl; omega

section
variable {m n L a b : Nat} (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat)
/-- slack at a vertex of the second part -/
def tb (a : Nat) (v : Fin n) : Int := sl (ga sa) a (pl (gb sb v) 1)
def ta (b : Nat) (s : Fin m) : Int := sl (gb sb) b (pl (ga sa s) 2)
/-- the loss that is covered by the slack, for the four sums -/
def capBL (a : Nat) : Int := su fun q => eb (OL (gb sb) (ga sa) (off D sb sa)) q * su fun w => bi (LB D sb q w) * (lam (gb sb) (ga sa) (off D sb sa) w - pos (lam (gb sb) (ga sa) (off D sb sa) w - tb sb sa a w))
def capBR (a : Nat) : Int := su fun q => eb (OR (gb sb) (ga sa) (off D sb sa)) q * su fun w => bi (LB D sb w q) * (rho (gb sb) (ga sa) (off D sb sa) w - pos (rho (gb sb) (ga sa) (off D sb sa) w - tb sb sa a w))
def capAL (b : Nat) : Int := su fun p => ea (OL (gb sb) (ga sa) (off D sb sa)) p * su fun t => bi (LA D sa p t) * (sig (gb sb) (ga sa) (off D sb sa) t - pos (sig (gb sb) (ga sa) (off D sb sa) t - ta sb sa b t))
def capAR (b : Nat) : Int := su fun p => ea (OR (gb sb) (ga sa) (off D sb sa)) p * su fun t => bi (LA D sa t p) * (mu (gb sb) (ga sa) (off D sb sa) t - pos (mu (gb sb) (ga sa) (off D sb sa) t - ta sb sa b t))
/-- the main terms of all wrong edges -/
def sumL : Int := su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) q p
def sumR : Int := su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) q p
def errB : Int := err (LB D sb) (eb (OL (gb sb) (ga sa) (off D sb sa))) (eb (OR (gb sb) (ga sa) (off D sb sa)))
def errA : Int := err (LA D sa) (ea (OL (gb sb) (ga sa) (off D sb sa))) (ea (OR (gb sb) (ga sa) (off D sb sa)))
def sumK : Int := Q4 fun v w s t => KP D sb sa v s w t

variable {D sb sa}
theorem NearAny.star (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (ha : 100 ≤ a) (hb : 100 ≤ b)
    (xa : excess (ga sa) a = 0) (xb : excess (gb sb) b = 0) :
    tri a (3 * a - m) * tri b (3 * b - n) - (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) + 4 * Q4 (SZ D sb sa)
      + 4 * (sumL D sb sa + sumR D sb sa - capBL D sb sa a - capBR D sb sa a - capAL D sb sa b - capAR D sb sa b) ≤
      4 * crossings D + 2 * sumK D sb sa + 2 * errB D sb sa + 2 * errA D sb sa := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have c1 := collect2 h.rb h.ra h.obb h.oaa h.oba h.oab
  have w1 := h.words_b2 hm hm2
  have w2 := h.words_a2 hn hn2
  have p1 := pairs_eq ob (gb_lt sb) (b := b)
  have p2 := pairs_eq oa h.ga_lt (b := a)
  have s1 := type_split (Rb := LB D sb) (Ra := LA D sa) (OL (gb sb) (ga sa) (off D sb sa)) (HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (lam (gb sb) (ga sa) (off D sb sa)) (sig (gb sb) (ga sa) (off D sb sa))
  have s2 := type_split (Rb := fun x y => LB D sb y x) (Ra := fun x y => LA D sa y x) (OR (gb sb) (ga sa) (off D sb sa)) (HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (rho (gb sb) (ga sa) (off D sb sa)) (mu (gb sb) (ga sa) (off D sb sa))
  have z := terms_sum (IV D sb sa) ob oa (gb_lt sb) h.ga_lt (off_lt D sb sa) fun q p r => h.swap hm hn hL ha hb q p r
  rw [s1] at z
  have z := (congrArg (· ≤ _) (congrArg (_ + ·) s2)).mp z
  have e : Q4 (NQ D sb sa) = Q4 fun v w s t => ne v w * (ne s t * PS (IV D sb sa) (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) v s w t) := rfl
  rw [← e] at z
  have l1 := loss_sum (R := LB D sb) (rho (gb sb) (ga sa) (off D sb sa)) (lam (gb sb) (ga sa) (off D sb sa)) (eb (OL (gb sb) (ga sa) (off D sb sa))) (eb (OR (gb sb) (ga sa) (off D sb sa))) (tb sb sa a)
    (fun v w r => by unfold tb; rw [ob.grp v w r]) (fun v => sl_nonneg xa (pl_lt _ _)) (fun _ => su_nonneg fun _ => bi_nonneg _) (fun _ => su_nonneg fun _ => bi_nonneg _) (eb_nonneg _) (eb_nonneg _)
  have l2 := loss_sum (R := LA D sa) (mu (gb sb) (ga sa) (off D sb sa)) (sig (gb sb) (ga sa) (off D sb sa)) (ea (OL (gb sb) (ga sa) (off D sb sa))) (ea (OR (gb sb) (ga sa) (off D sb sa))) (ta sb sa b)
    (fun v w r => by unfold ta; rw [oa.grp v w r]) (fun v => sl_nonneg xb (pl_lt _ _)) (fun _ => su_nonneg fun _ => bi_nonneg _) (fun _ => su_nonneg fun _ => bi_nonneg _) (ea_nonneg _) (ea_nonneg _)
  have e1 : (su fun v => su fun w => bi (LB D sb v w) * (XB a D sb sa v w * XB a D sb sa v w + XB a D sb sa v w)) =
      su fun v => su fun w => bi (LB D sb v w) * (pos (rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w - tb sb sa a v) * pos (rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w - tb sb sa a v)
        + pos (rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w - tb sb sa a v)) :=
    su_congr fun v => su_congr fun w => by
      have : XB a D sb sa v w = pos (rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w - tb sb sa a v) := by unfold XB tb; rw [sl_dev]; exact congrArg pos (by omega)
      rw [this]
  have e2 : (su fun s => su fun t => bi (LA D sa s t) * (XA b D sb sa s t * XA b D sb sa s t + XA b D sb sa s t)) =
      su fun s => su fun t => bi (LA D sa s t) * (pos (mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t - ta sb sa b s) * pos (mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t - ta sb sa b s)
        + pos (mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t - ta sb sa b s)) :=
    su_congr fun s => su_congr fun t => by
      have : XA b D sb sa s t = pos (mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t - ta sb sa b s) := by unfold XA ta; rw [sl_dev]; exact congrArg pos (by omega)
      rw [this]
  rw [e1] at w1
  rw [e2] at w2
  unfold sumK sumL sumR capBL capBR capAL capAR errB errA
  have p1 : 2 * NB D sb = tri b (3 * b - n) + (sqd (gb sb) b - (3 * b - n)) := p1
  have p2 : 2 * NA D sa = tri a (3 * a - m) + (sqd (ga sa) a - (3 * a - m)) := p2
  generalize sqd (gb sb) b - (3 * b - n) = h2 at *
  generalize sqd (ga sa) a - (3 * a - m) = e2 at *
  generalize tri a (3 * a - m) = Ta at *
  generalize tri b (3 * b - n) = Tb at *
  have r1 : 2 * (NB D sb * Ta) = (Tb + h2) * Ta := by rw [← p1]; grind
  have r2 : 2 * (NA D sa * Tb) = (Ta + e2) * Tb := by rw [← p2]; grind
  have r3 : 4 * (NB D sb * NA D sa) = (Tb + h2) * (Ta + e2) := by rw [← p1, ← p2]; grind
  have r4 : (Tb + h2) * Ta + (Ta + e2) * Tb - (Tb + h2) * (Ta + e2) = Ta * Tb - e2 * h2 := by grind
  omega
end
end BookCrossing.Stable
