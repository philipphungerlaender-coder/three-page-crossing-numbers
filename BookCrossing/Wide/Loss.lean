import BookCrossing.Few.Both
import BookCrossing.Surplus.Mir
/-!
# The losses of the wrong edges between opposite groups

The wrong edges at a vertex that are not free (`lamP`, `rhoP`, `sigP`, `muP`) cost something in the words of all vertices on one side of it (`Close.words_pay`), and only they reduce the value of a wrong edge between opposite groups (`Close.GL_le`, `Close.GR_le`). Nothing is assumed about the sizes of the groups.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {n : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool}
/-- the loss compared with the free part -/
theorem loss_free (e y : Fin n → Int) (he : ∀ v w, R v w = true → e v = e w) (q : Fin n) :
    (su fun w => bi (R q w) * y w) + rg R q * e q ≤ su fun w => bi (R q w) * pos (e w + y w) := by
  unfold rg
  rw [← su_smul', ← su_add]
  refine su_le fun w => ?_
  rw [← Int.mul_add]
  exact bi_mul_le fun r => by rw [he q w r]; have := le_pos (e w + y w); omega
end

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-! the numbers of wrong edges that are not free -/
def lamP (a : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (w : Fin n) : Int := pos (dev (ga sa) a (pl (gb sb w) 1) + lam (gb sb) (ga sa) (off D sb sa) w)
def rhoP (a : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (w : Fin n) : Int := pos (dev (ga sa) a (pl (gb sb w) 1) + rho (gb sb) (ga sa) (off D sb sa) w)
def sigP (b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (t : Fin m) : Int := pos (dev (gb sb) b (pl (ga sa t) 2) + sig (gb sb) (ga sa) (off D sb sa) t)
def muP (b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (t : Fin m) : Int := pos (dev (gb sb) b (pl (ga sa t) 2) + mu (gb sb) (ga sa) (off D sb sa) t)
/-- the costs of all words -/
def TB (a : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Int := su fun v => su fun w => bi (LB D sb v w) * XB D sb sa a v w
def TA (b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Int := su fun s => su fun t => bi (LA D sa s t) * XA D sb sa b s t
theorem TB_nonneg : 0 ≤ TB a D sb sa := su_nonneg fun _ => su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (W3_nonneg _ _)
theorem T_le : TB a D sb sa + TA b D sb sa ≤ surplus D sb sa a b := by
  have := surplus_parts (D := D) (sb := sb) (sa := sa) (a := a) (b := b)
  unfold surplus TB TA; omega

theorem pos_part {e x y : Int} (hx : 0 ≤ x) : 2 * (pos (e + y) * (pos (e + y) + 1)) ≤ 2 * ((e + x + y) * (e + x + y + 1)) := by
  rcases (by omega : e + y ≤ 0 ∨ 1 ≤ e + y) with g | g
  · rw [pos_of_neg g]
    have := mul_succ_nonneg (e + x + y); omega
  · rw [pos_of_nonneg (by omega)]
    have := Int.mul_le_mul (by omega : e + y ≤ e + x + y) (by omega : e + y + 1 ≤ e + x + y + 1) (by omega) (by omega)
    omega
theorem Close.XB_mid (h : Close L a b D sb sa) {v w : Fin n} (r : LB D sb v w = true) :
    2 * ((dev (ga sa) a (pl (gb sb v) 1) + rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w) * (dev (ga sa) a (pl (gb sb v) 1) + rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w + 1)) ≤ XB D sb sa a v w := by
  rw [h.XB_eq r]
  have h1 := mul_succ_nonneg (dev (ga sa) a (gb sb v) - (rho (gb sb) (ga sa) (off D sb sa) v + rho' (gb sb) (ga sa) (off D sb sa) v) + lam' (gb sb) (ga sa) (off D sb sa) w)
  have h2 := mul_succ_nonneg (dev (ga sa) a (pl (gb sb v) 2) - (lam' (gb sb) (ga sa) (off D sb sa) w + lam (gb sb) (ga sa) (off D sb sa) w) + rho' (gb sb) (ga sa) (off D sb sa) v)
  unfold wt3; omega
theorem Close.XA_mid (h : Close L a b D sb sa) {s t : Fin m} (r : LA D sa s t = true) :
    2 * ((dev (gb sb) b (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t) * (dev (gb sb) b (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t + 1)) ≤ XA D sb sa b s t := by
  rw [h.XA_eq r]
  have h1 := mul_succ_nonneg (dev (gb sb) b (ga sa s) - (sig' (gb sb) (ga sa) (off D sb sa) t + sig (gb sb) (ga sa) (off D sb sa) t) + mu' (gb sb) (ga sa) (off D sb sa) s)
  have h2 := mul_succ_nonneg (dev (gb sb) b (pl (ga sa s) 1) - (mu (gb sb) (ga sa) (off D sb sa) s + mu' (gb sb) (ga sa) (off D sb sa) s) + sig' (gb sb) (ga sa) (off D sb sa) t)
  unfold wt3; omega
/-- the words pay for the four kinds of losses -/
theorem Close.words_pay (h : Close L a b D sb sa) :
    (su fun v => su fun w => bi (LB D sb v w) * (2 * (lamP a D sb sa w * (lamP a D sb sa w + 1)))) ≤ TB a D sb sa ∧
    (su fun v => su fun w => bi (LB D sb w v) * (2 * (rhoP a D sb sa w * (rhoP a D sb sa w + 1)))) ≤ TB a D sb sa ∧
    (su fun v => su fun w => bi (LA D sa v w) * (2 * (sigP b D sb sa w * (sigP b D sb sa w + 1)))) ≤ TA b D sb sa ∧
    (su fun v => su fun w => bi (LA D sa w v) * (2 * (muP b D sb sa w * (muP b D sb sa w + 1)))) ≤ TA b D sb sa := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have eb := fun v => edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) v
  have ea := fun v => edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) v
  refine ⟨su_le fun v => su_le fun w => bi_mul_le fun r => ?_, ?_, su_le fun v => su_le fun w => bi_mul_le fun r => ?_, ?_⟩
  · refine Int.le_trans ?_ (h.XB_mid r)
    unfold lamP
    rw [ob.grp v w r]
    exact pos_part (eb v).1
  · unfold TB
    rw [su_comm fun v w => bi (LB D sb v w) * XB D sb sa a v w]
    refine su_le fun v => su_le fun w => bi_mul_le fun r => ?_
    refine Int.le_trans ?_ (h.XB_mid r)
    unfold rhoP
    have := pos_part (e := dev (ga sa) a (pl (gb sb w) 1)) (y := rho (gb sb) (ga sa) (off D sb sa) w) (eb v).2.2.1
    rwa [show dev (ga sa) a (pl (gb sb w) 1) + rho (gb sb) (ga sa) (off D sb sa) w + lam (gb sb) (ga sa) (off D sb sa) v = dev (ga sa) a (pl (gb sb w) 1) + lam (gb sb) (ga sa) (off D sb sa) v + rho (gb sb) (ga sa) (off D sb sa) w by omega]
  · refine Int.le_trans ?_ (h.XA_mid r)
    unfold sigP
    rw [oa.grp v w r]
    exact pos_part (ea v).1
  · unfold TA
    rw [su_comm fun v w => bi (LA D sa v w) * XA D sb sa b v w]
    refine su_le fun v => su_le fun w => bi_mul_le fun r => ?_
    refine Int.le_trans ?_ (h.XA_mid r)
    unfold muP
    have := pos_part (e := dev (gb sb) b (pl (ga sa w) 2)) (y := mu (gb sb) (ga sa) (off D sb sa) w) (ea v).2.2.1
    rwa [show dev (gb sb) b (pl (ga sa w) 2) + mu (gb sb) (ga sa) (off D sb sa) w + sig (gb sb) (ga sa) (off D sb sa) v = dev (gb sb) b (pl (ga sa w) 2) + sig (gb sb) (ga sa) (off D sb sa) v + mu (gb sb) (ga sa) (off D sb sa) w by omega]

/-- the loss of an edge with `f = 2` -/
theorem Close.GL_le (h : Close L a b D sb sa) (q : Fin n) (p : Fin m) :
    GL a b D sb sa q p ≤ EL D sb sa q p + (su fun w => bi (LB D sb q w) * lamP a D sb sa w) + su fun t => bi (LA D sa p t) * sigP b D sb sa t := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have f1 : (su fun w => bi (LB D sb q w) * lam (gb sb) (ga sa) (off D sb sa) w) + rg (LB D sb) q * dev (ga sa) a (pl (gb sb q) 1) ≤ su fun w => bi (LB D sb q w) * lamP a D sb sa w :=
    loss_free (fun v => dev (ga sa) a (pl (gb sb v) 1)) (lam (gb sb) (ga sa) (off D sb sa)) (fun v w r => by rw [ob.grp v w r]) q
  have f2 : (su fun w => bi (LA D sa p w) * sig (gb sb) (ga sa) (off D sb sa) w) + rg (LA D sa) p * dev (gb sb) b (pl (ga sa p) 2) ≤ su fun w => bi (LA D sa p w) * sigP b D sb sa w :=
    loss_free (fun v => dev (gb sb) b (pl (ga sa v) 2)) (sig (gb sb) (ga sa) (off D sb sa)) (fun v w r => by rw [oa.grp v w r]) p
  unfold GL gval EL
  dsimp only
  rw [Int.mul_neg, Int.mul_neg]
  omega
/-- the loss of an edge with `f = 1` -/
theorem Close.GR_le (h : Close L a b D sb sa) (q : Fin n) (p : Fin m) :
    GR a b D sb sa q p ≤ ER D sb sa q p + (su fun w => bi (LB D sb w q) * rhoP a D sb sa w) + su fun t => bi (LA D sa t p) * muP b D sb sa t := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have f1 : (su fun w => bi (LB D sb w q) * rho (gb sb) (ga sa) (off D sb sa) w) + rg (fun x y => LB D sb y x) q * dev (ga sa) a (pl (gb sb q) 1) ≤ su fun w => bi (LB D sb w q) * rhoP a D sb sa w :=
    loss_free (fun v => dev (ga sa) a (pl (gb sb v) 1)) (rho (gb sb) (ga sa) (off D sb sa)) (fun v w r => by rw [ob.grp w v r]) q
  have f2 : (su fun w => bi (LA D sa w p) * mu (gb sb) (ga sa) (off D sb sa) w) + rg (fun x y => LA D sa y x) p * dev (gb sb) b (pl (ga sa p) 2) ≤ su fun w => bi (LA D sa w p) * muP b D sb sa w :=
    loss_free (fun v => dev (gb sb) b (pl (ga sa v) 2)) (mu (gb sb) (ga sa) (off D sb sa)) (fun v w r => by rw [oa.grp w v r]) p
  unfold GR gval ER
  dsimp only
  rw [Int.mul_neg, Int.mul_neg]
  omega
theorem side_nonneg (O : Fin n → Fin m → Bool) : 0 ≤ side D sb sa O := su_nonneg fun v => su_nonneg fun w => Int.mul_nonneg (bi_nonneg _) (by
  have e1 := edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) v
  have e2 := edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) w
  exact Int.add_nonneg (Int.mul_nonneg e1.2.1 (eb_nonneg _ _)) (Int.mul_nonneg (eb_nonneg _ _) e2.2.2.2))
/-- sums over a set of edges, with losses that belong to the ends -/
theorem ends_sum (O : Fin n → Fin m → Bool) (V W : Fin n → Fin m → Int) (A : Fin n → Int) (B : Fin m → Int) (h : ∀ q p, V q p ≤ W q p + A q + B p) :
    (su fun q => su fun p => bi (O q p) * V q p) ≤ (su fun q => su fun p => bi (O q p) * W q p) + (su fun q => eb O q * A q) + su fun p => ea O p * B p := by
  have e1 : (su fun q => eb O q * A q) = su fun q => su fun p => bi (O q p) * A q := su_congr fun q => (su_smul' _ _).symm
  have e2 : (su fun p => ea O p * B p) = su fun q => su fun p => bi (O q p) * B p := by
    rw [su_comm fun q p => bi (O q p) * B p]; exact su_congr fun p => (su_smul' _ _).symm
  rw [e1, e2, ← su_add, ← su_add]
  refine su_le fun q => ?_
  rw [← su_add, ← su_add]
  refine su_le fun p => ?_
  rw [← Int.mul_add, ← Int.mul_add]
  exact bi_mul_le fun _ => h q p

end
end BookCrossing.Stable
