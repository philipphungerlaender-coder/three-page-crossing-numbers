import BookCrossing.Value.Check0
import BookCrossing.Value.Check1
import BookCrossing.Stable.Collect
/-!
# The sharper local inequality for a drawing
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem okAll2_all {sv sw : Nat} (hv : sv = 0 ∨ sv = 2 ∨ sv = 4 ∨ sv = 6) (hw : sw = 0 ∨ sw = 2 ∨ sw = 4 ∨ sw = 6) : okAll2 sv sw = true := by
  rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl
  · exact loc2_00
  · exact loc2_02
  · exact loc2_04
  · exact loc2_06
  · exact loc2_20
  · exact loc2_22
  · exact loc2_24
  · exact loc2_26
  · exact loc2_40
  · exact loc2_42
  · exact loc2_44
  · exact loc2_46
  · exact loc2_60
  · exact loc2_62
  · exact loc2_64
  · exact loc2_66
theorem ineq2_nonneg {sv sw ss st : Nat} (hv : sv = 0 ∨ sv = 2 ∨ sv = 4 ∨ sv = 6) (hw : sw = 0 ∨ sw = 2 ∨ sw = 4 ∨ sw = 6) (hs : ss = 1 ∨ ss = 3 ∨ ss = 5) (ht : st = 1 ∨ st = 3 ∨ st = 5)
    {vw s_t vs vt ws wt : Bool} (h : okL sv sw ss st vw s_t vs vt ws wt = true) {f1 f2 f3 f4 : Nat} (h1 : f1 < 3) (h2 : f2 < 3) (h3 : f3 < 3) (h4 : f4 < 3) :
    0 ≤ ineq2 sv sw ss st vw s_t vs vt ws wt f1 f2 f3 f4 := by
  have a0 := okAll2_all hv hw
  have a1 := List.all_eq_true.1 a0 ss (by rcases hs with rfl | rfl | rfl <;> decide)
  have a2 := List.all_eq_true.1 a1 st (by rcases ht with rfl | rfl | rfl <;> decide)
  have a3 := List.all_eq_true.1 a2 vw (mem_tf _)
  have a4 := List.all_eq_true.1 a3 s_t (mem_tf _)
  have a5 := List.all_eq_true.1 a4 vs (mem_tf _)
  have a6 := List.all_eq_true.1 a5 vt (mem_tf _)
  have a7 := List.all_eq_true.1 a6 ws (mem_tf _)
  have a8 := List.all_eq_true.1 a7 wt (mem_tf _)
  rw [h, Bool.not_true, Bool.false_or] at a8
  have b1 := List.all_eq_true.1 a8 f1 (mem_threeL h1)
  have b2 := List.all_eq_true.1 b1 f2 (mem_threeL h2)
  have b3 := List.all_eq_true.1 b2 f3 (mem_threeL h3)
  exact nonneg_iff (List.all_eq_true.1 b3 f4 (mem_threeL h4))

theorem ni_swap (a b c d : Bool) : (!(c || d || a || b)) = !(a || b || c || d) := by cases a <;> cases b <;> cases c <;> cases d <;> rfl
theorem ni_swap' (a b c d : Bool) : (!(b || a || d || c)) = !(a || b || c || d) := by cases a <;> cases b <;> cases c <;> cases d <;> rfl

section
variable {m n : Nat} (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat)
/-- the deduction for the edges `q p` and `w t` -/
def KP (q : Fin n) (p : Fin m) (w : Fin n) (t : Fin m) : Int := kap (gb sb q) (ga sa p) (off D sb sa q p) (gb sb w) (ga sa t) (off D sb sa w t)
/-- no pair in the wrong order -/
def NI (v w : Fin n) (s t : Fin m) : Bool := !(IV D sb sa v s || IV D sb sa v t || IV D sb sa w s || IV D sb sa w t)
/-- crossings left between neighbouring groups -/
def SZ (v w : Fin n) (s t : Fin m) : Int :=
  wh (LB D sb v w && LA D sa s t && NI D sb sa v w s t) (s0 (gb sb v) (ga sa s) (off D sb sa v s) (off D sb sa v t) (off D sb sa w s) (off D sb sa w t))
variable {D sb sa}

/-- **The sharper local inequality for a drawing.** -/
theorem point2 (rb : ∀ v, sb v = 0 ∨ sb v = 2 ∨ sb v = 4 ∨ sb v = 6) (ra : ∀ s, sa s = 1 ∨ sa s = 3 ∨ sa s = 5)
    (obb : ∀ v w, sb v + 2 ≤ sb w → D.b v < D.b w) (oaa : ∀ s t, sa s + 2 ≤ sa t → D.a s < D.a t)
    (oba : ∀ v s, sb v + 2 ≤ sa s → D.b v < D.a s) (oab : ∀ v s, sa s + 2 ≤ sb v → D.a s < D.b v)
    {v w : Fin n} (hv : v ≠ w) {s t : Fin m} (hs : s ≠ t) :
    0 ≤ kr D s t v w + kr D t s v w + (bi (LB D sb v w) + bi (LB D sb w v)) * (bi (LA D sa s t) + bi (LA D sa t s))
      - bi (LB D sb v w) * bi (Nat.beq (WB D sb sa v w s) (WB D sb sa v w t)) - bi (LB D sb w v) * bi (Nat.beq (WB D sb sa w v s) (WB D sb sa w v t))
      - bi (LA D sa s t) * bi (Nat.beq (WA D sb sa s t v) (WA D sb sa s t w)) - bi (LA D sa t s) * bi (Nat.beq (WA D sb sa t s v) (WA D sb sa t s w))
      - (QQ D sb sa v s w t + QQ D sb sa v t w s + QQ D sb sa w s v t + QQ D sb sa w t v s)
      + KP D sb sa v s w t + KP D sb sa v t w s - (SZ D sb sa v w s t + SZ D sb sa w v s t + SZ D sb sa v w t s + SZ D sb sa w v t s) := by
  have nb : D.b v ≠ D.b w := fun e => hv (D.b_inj _ _ e)
  have na : D.a s ≠ D.a t := fun e => hs (D.a_inj _ _ e)
  have ha : ∀ s, ga sa s < 3 := by intro s; unfold ga; have := ra s; omega
  have ok : okL (sb v) (sb w) (sa s) (sa t) (decide (D.b v < D.b w)) (decide (D.a s < D.a t)) (decide (D.b v < D.a s)) (decide (D.b v < D.a t)) (decide (D.b w < D.a s)) (decide (D.b w < D.a t)) = true := by
    unfold okL
    rw [okO_lt (obb v w) (obb w v), okO_lt (oaa s t) (oaa t s), okO_lt (oba v s) (oab v s), okO_lt (oba v t) (oab v t), okO_lt (oba w s) (oab w s), okO_lt (oba w t) (oab w t),
      okT_lt nb (D.ab s w).symm (D.ab s v).symm, okT_lt nb (D.ab t w).symm (D.ab t v).symm, okT_lt (D.ab s v).symm na (D.ab t v).symm, okT_lt (D.ab s w).symm na (D.ab t w).symm]
    rfl
  have c1 := cross_eq (D := D) (sb := sb) ha hv hs
  have c2 := cross_eq (D := D) (sb := sb) ha hv hs.symm
  have e : (decide (D.b v < D.a s) != decide (D.a t < D.a s)) = (decide (D.b v < D.a s) == decide (D.a s < D.a t)) := by
    rw [← not_lt na]; cases decide (D.b v < D.a s) <;> cases decide (D.a s < D.a t) <;> rfl
  rw [e] at c2
  have h : 0 ≤ bi (((decide (D.b v < D.b w) == decide (D.b w < D.a s)) != (decide (D.b v < D.a t) != decide (D.a s < D.a t))) &&
          Nat.beq (pgS (gb sb v) (ga sa s) (off D sb sa v s)) (pgS (gb sb w) (ga sa t) (off D sb sa w t)))
      + bi (((decide (D.b v < D.b w) == decide (D.b w < D.a t)) != (decide (D.b v < D.a s) == decide (D.a s < D.a t))) &&
          Nat.beq (pgS (gb sb v) (ga sa t) (off D sb sa v t)) (pgS (gb sb w) (ga sa s) (off D sb sa w s)))
      + (bi (LB D sb v w) + bi (lefB (sb w) (sb v) (!decide (D.b v < D.b w)))) * (bi (LA D sa s t) + bi (lefA (sa t) (sa s) (!decide (D.a s < D.a t))))
      - bi (LB D sb v w && Nat.beq (WB D sb sa v w s) (WB D sb sa v w t)) - bi (lefB (sb w) (sb v) (!decide (D.b v < D.b w)) && Nat.beq (WB D sb sa w v s) (WB D sb sa w v t))
      - bi (LA D sa s t && Nat.beq (WA D sb sa s t v) (WA D sb sa s t w)) - bi (lefA (sa t) (sa s) (!decide (D.a s < D.a t)) && Nat.beq (WA D sb sa t s v) (WA D sb sa t s w))
      - (psi (gb sb v) (gb sb w) (ga sa s) (ga sa t) (lefB (sb w) (sb v) (!decide (D.b v < D.b w))) (LB D sb v w) (lefA (sa t) (sa s) (!decide (D.a s < D.a t))) (LA D sa s t)
            (off D sb sa v s) (off D sb sa w t) (off D sb sa w s) (off D sb sa v t) (IV D sb sa v s) (IV D sb sa w t) (IV D sb sa w s) (IV D sb sa v t)
        + psi (gb sb v) (gb sb w) (ga sa t) (ga sa s) (lefB (sb w) (sb v) (!decide (D.b v < D.b w))) (LB D sb v w) (LA D sa s t) (lefA (sa t) (sa s) (!decide (D.a s < D.a t)))
            (off D sb sa v t) (off D sb sa w s) (off D sb sa w t) (off D sb sa v s) (IV D sb sa v t) (IV D sb sa w s) (IV D sb sa w t) (IV D sb sa v s)
        + psi (gb sb w) (gb sb v) (ga sa s) (ga sa t) (LB D sb v w) (lefB (sb w) (sb v) (!decide (D.b v < D.b w))) (lefA (sa t) (sa s) (!decide (D.a s < D.a t))) (LA D sa s t)
            (off D sb sa w s) (off D sb sa v t) (off D sb sa v s) (off D sb sa w t) (IV D sb sa w s) (IV D sb sa v t) (IV D sb sa v s) (IV D sb sa w t)
        + psi (gb sb w) (gb sb v) (ga sa t) (ga sa s) (LB D sb v w) (lefB (sb w) (sb v) (!decide (D.b v < D.b w))) (LA D sa s t) (lefA (sa t) (sa s) (!decide (D.a s < D.a t)))
            (off D sb sa w t) (off D sb sa v s) (off D sb sa v t) (off D sb sa w s) (IV D sb sa w t) (IV D sb sa v s) (IV D sb sa v t) (IV D sb sa w s))
      + KP D sb sa v s w t + KP D sb sa v t w s
      - (wh (LB D sb v w && LA D sa s t && NI D sb sa v w s t) (s0 (gb sb v) (ga sa s) (off D sb sa v s) (off D sb sa v t) (off D sb sa w s) (off D sb sa w t))
        + wh (lefB (sb w) (sb v) (!decide (D.b v < D.b w)) && LA D sa s t && NI D sb sa v w s t) (s0 (gb sb w) (ga sa s) (off D sb sa w s) (off D sb sa w t) (off D sb sa v s) (off D sb sa v t))
        + wh (LB D sb v w && lefA (sa t) (sa s) (!decide (D.a s < D.a t)) && NI D sb sa v w s t) (s0 (gb sb v) (ga sa t) (off D sb sa v t) (off D sb sa v s) (off D sb sa w t) (off D sb sa w s))
        + wh (lefB (sb w) (sb v) (!decide (D.b v < D.b w)) && lefA (sa t) (sa s) (!decide (D.a s < D.a t)) && NI D sb sa v w s t) (s0 (gb sb w) (ga sa t) (off D sb sa w t) (off D sb sa w s) (off D sb sa v t) (off D sb sa v s))) :=
    ineq2_nonneg (rb v) (rb w) (ra s) (ra t) ok (off_lt D sb sa v s) (off_lt D sb sa v t) (off_lt D sb sa w s) (off_lt D sb sa w t)
  rw [c1, c2, LB_rev hv, LA_rev hs, bi_and, bi_and, bi_and, bi_and] at h
  have n1 : NI D sb sa w v s t = NI D sb sa v w s t := ni_swap _ _ _ _
  have n2 : NI D sb sa v w t s = NI D sb sa v w s t := ni_swap' _ _ _ _
  have n3 : NI D sb sa w v t s = NI D sb sa v w s t := (ni_swap _ _ _ _).trans n2
  unfold SZ
  rw [n1, n2, n3]
  exact h
end
end BookCrossing.Stable
