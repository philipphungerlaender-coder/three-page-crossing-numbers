import BookCrossing.Square.Word
import BookCrossing.Lower.Main
/-!
# The vertices of `B_{c+2}` with exactly one wrong edge to the left neighbour

A cell is a wrong edge with `f = 2` between `B_{c+2}` and a vertex of `A_{c+2}` after `p`. The vertices in `zone` are the only ones for which cells can pay.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag


section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int} {p s : Fin m}
/-- what the words of `t` and the vertices before `t` cost -/
def AA (b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (t : Fin m) : Int := su fun s => bi (LA D sa s t) * XA D sb sa b s t
theorem AA_nonneg (t : Fin m) : 0 ≤ AA b D sb sa t := su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (XA_nonneg _ _)
theorem AA_sum (h : Close L a b D sb sa) (j : Nat) : (su fun t => bi (Nat.beq (ga sa t) j) * AA b D sb sa t) = SXA D sb sa b j := by
  have oa := ord_a (D := D) h.ra
  unfold SXA AA
  rw [su_comm fun s t => bi (LA D sa s t) * (bi (Nat.beq (ga sa s) j) * XA D sb sa b s t)]
  refine su_congr fun t => ?_
  rw [← su_smul]
  refine su_congr fun s => ?_
  rw [Int.mul_left_comm]
  exact bi_mul_congr fun r => by rw [oa.grp s t r]
/-- the other vertices of `A_{c+2}` come after `p` -/
theorem Cor.after (h : Cor R L a b D sb sa c μ τ β p s) (t : Fin m) : LA D sa p t = (!decide (p = t) && Nat.beq (ga sa t) (pl c 2)) := by
  have oa := ord_a (D := D) h.near.ra
  by_cases it : ga sa t = pl c 2
  · rcases oa.tot p t (h.hp.trans it.symm) with e | e | e
    · subst e; rw [oa.irr, decide_eq_true rfl]; rfl
    · have g : p ≠ t := fun g => by rw [g, oa.irr] at e; exact Bool.noConfusion e
      rw [e, decide_eq_false g, it, Nat.beq_refl]; rfl
    · have := ex_su (P := fun y => LA D sa y p) e
      have := h.lp
      unfold lf at this; omega
  · rw [beq_ne it, Bool.and_false]
    cases e : LA D sa p t
    · rfl
    · exact absurd ((oa.grp p t e).symm.trans h.hp) it

/-- the vertices of `B_{c+2}` with exactly one wrong edge to the left neighbour, with `f = 2` -/
def zone (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (c : Nat) (v : Fin n) : Bool := Nat.beq (gb sb v) (pl c 2) && (decide (lam (gb sb) (ga sa) (off D sb sa) v = 1) && decide (lam' (gb sb) (ga sa) (off D sb sa) v = 0))
theorem zone_iff {v : Fin n} : zone D sb sa c v = true ↔ gb sb v = pl c 2 ∧ lam (gb sb) (ga sa) (off D sb sa) v = 1 ∧ lam' (gb sb) (ga sa) (off D sb sa) v = 0 := by
  unfold zone; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff]
/-- the words of two vertices in `zone` -/
theorem Cor.XB_zone (h : Cor R L a b D sb sa c μ τ β p s) {v w : Fin n} (r : LB D sb v w = true) (zv : zone D sb sa c v = true) (zw : zone D sb sa c w = true) :
    XB D sb sa a v w = (rho (gb sb) (ga sa) (off D sb sa) v * rho (gb sb) (ga sa) (off D sb sa) v + rho (gb sb) (ga sa) (off D sb sa) v * rho' (gb sb) (ga sa) (off D sb sa) v
      + rho' (gb sb) (ga sa) (off D sb sa) v * rho' (gb sb) (ga sa) (off D sb sa) v - rho (gb sb) (ga sa) (off D sb sa) v - rho' (gb sb) (ga sa) (off D sb sa) v) * 4 := by
  have zv := zone_iff.1 zv
  have zw := zone_iff.1 zw
  rw [h.XB2 r zv.1, zw.2.1, zw.2.2, word_cell]
/-- an additional crossing in terms of the pages -/
theorem Cor.sr_eq (h : Cor R L a b D sb sa c μ τ β p s) {v w : Fin n} {s t : Fin m} (r1 : LB D sb v w = true) (r3 : LA D sa s t = true) (j1 : gb sb v = pl c 2) (j2 : ga sa s = pl c 2) :
    SR D sb sa v w s t = slk (off D sb sa v t) (off D sb sa v s) (off D sb sa w t) := by
  have j3 := ((ord_a (D := D) h.near.ra).grp s t r3).symm.trans j2
  unfold SR nR
  rw [nov_false h.drw.hI, r1, r3, j1, j2, j3, Nat.beq_refl]; rfl
/-- the words of the vertices of `A_{c+2}` -/
theorem Cor.XA2 (h : Cor R L a b D sb sa c μ τ β p s) {s t : Fin m} (r : LA D sa s t = true) (js : ga sa s = pl c 2) : XA D sb sa b s t =
    wt3 (-β - (sig' (gb sb) (ga sa) (off D sb sa) t + sig (gb sb) (ga sa) (off D sb sa) t) + mu' (gb sb) (ga sa) (off D sb sa) s)
      (-μ - (mu (gb sb) (ga sa) (off D sb sa) s + mu' (gb sb) (ga sa) (off D sb sa) s) + sig' (gb sb) (ga sa) (off D sb sa) t)
      (-τ + mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t) := by
  have pp := pl_12 h.hc
  rw [h.near.XA_eq r, js, pp.2.2.1, pp.2.2.2, h.u0, h.u1, h.u2]
end
end BookCrossing.Stable
