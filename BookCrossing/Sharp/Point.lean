import BookCrossing.Sharp.LocalCheck0
import BookCrossing.Sharp.LocalCheck1
import BookCrossing.Full.Point
/-!
# The local inequality with additional terms for a drawing, and its sum over all pairs of vertices
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem okN_all {sv sw : Nat} (hv : sv = 0 ∨ sv = 2 ∨ sv = 4 ∨ sv = 6) (hw : sw = 0 ∨ sw = 2 ∨ sw = 4 ∨ sw = 6) : okN sv sw = true := by
  rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl
  · exact locN_00
  · exact locN_02
  · exact locN_04
  · exact locN_06
  · exact locN_20
  · exact locN_22
  · exact locN_24
  · exact locN_26
  · exact locN_40
  · exact locN_42
  · exact locN_44
  · exact locN_46
  · exact locN_60
  · exact locN_62
  · exact locN_64
  · exact locN_66
theorem ineqN_nonneg {sv sw ss st : Nat} (hv : sv = 0 ∨ sv = 2 ∨ sv = 4 ∨ sv = 6) (hw : sw = 0 ∨ sw = 2 ∨ sw = 4 ∨ sw = 6) (hs : ss = 1 ∨ ss = 3 ∨ ss = 5) (ht : st = 1 ∨ st = 3 ∨ st = 5)
    {vw s_t vs vt ws wt : Bool} (h : okL sv sw ss st vw s_t vs vt ws wt = true) {f1 f2 f3 f4 : Nat} (h1 : f1 < 3) (h2 : f2 < 3) (h3 : f3 < 3) (h4 : f4 < 3) :
    0 ≤ ineqN sv sw ss st vw s_t vs vt ws wt f1 f2 f3 f4 := by
  have a0 := okN_all hv hw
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

theorem nR_b {j i i' : Nat} {a b c d lb la : Bool} {f0 f1 f4 : Nat} (h : lb = false) : nR j i i' a b c d lb la f0 f1 f4 = false := by
  unfold nR; rw [h, Bool.false_and, Bool.false_and, Bool.and_false, Bool.and_false]
theorem nR_a {j i i' : Nat} {a b c d lb la : Bool} {f0 f1 f4 : Nat} (h : la = false) : nR j i i' a b c d lb la f0 f1 f4 = false := by
  unfold nR; rw [h, Bool.and_false, Bool.false_and, Bool.and_false, Bool.and_false]
theorem nL_b {j i i' : Nat} {a b c d lb la : Bool} {f0 f1 f4 : Nat} (h : lb = false) : nL j i i' a b c d lb la f0 f1 f4 = false := by
  unfold nL; rw [h, Bool.false_and, Bool.false_and, Bool.and_false, Bool.and_false]
theorem nL_a {j i i' : Nat} {a b c d lb la : Bool} {f0 f1 f4 : Nat} (h : la = false) : nL j i i' a b c d lb la f0 f1 f4 = false := by
  unfold nL; rw [h, Bool.and_false, Bool.false_and, Bool.and_false, Bool.and_false]
theorem dbB_same {j j' i f1 i' f4 : Nat} (h : j = j') : dbB j i f1 j' i' f4 = false := by
  unfold dbB; rw [h, Nat.beq_refl, Bool.not_true, Bool.false_and, Bool.and_false]
theorem dbB_opp {j j' i f1 f4 : Nat} (h : j < 3) (h' : j' < 3) : dbB j i f1 j' i f4 = false := by
  cases e : dbB j i f1 j' i f4
  · rfl
  · unfold dbB dbS at e
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at e
    obtain ⟨⟨⟨e1, _⟩, ⟨e2, _⟩⟩, e3, _⟩ := e
    have e1 : i = (j + 1) % 3 := beq_iff.1 e1
    have e2 : i = (j' + 1) % 3 := beq_iff.1 e2
    have : j = j' := by omega
    rw [this, Nat.beq_refl] at e3; exact Bool.noConfusion e3

section
variable {m n : Nat} (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat)
/-- both edges are wrong edges between opposite groups, on the same page and in different groups -/
def DP (v : Fin n) (s : Fin m) (w : Fin n) (t : Fin m) : Bool := dbB (gb sb v) (ga sa s) (off D sb sa v s) (gb sb w) (ga sa t) (off D sb sa w t)
/-- the outer edge between two neighbouring groups `B_j`, `A_j` has another page than the two edges at its ends -/
def SR (v w : Fin n) (s t : Fin m) : Bool :=
  nR (gb sb v) (ga sa s) (ga sa t) (IV D sb sa v s) (IV D sb sa v t) (IV D sb sa w s) (IV D sb sa w t) (LB D sb v w) (LA D sa s t) (off D sb sa v t) (off D sb sa v s) (off D sb sa w t)
/-- the outer edge between two neighbouring groups `A_i`, `B_{i+1}` has another page than the two edges at its ends -/
def SL (v w : Fin n) (s t : Fin m) : Bool :=
  nL (gb sb v) (ga sa s) (ga sa t) (IV D sb sa v s) (IV D sb sa v t) (IV D sb sa w s) (IV D sb sa w t) (LB D sb v w) (LA D sa s t) (off D sb sa w s) (off D sb sa v s) (off D sb sa w t)
variable {D sb sa}
/-- **The local inequality with additional terms.** -/
theorem pointN (rb : ∀ v, sb v = 0 ∨ sb v = 2 ∨ sb v = 4 ∨ sb v = 6) (ra : ∀ s, sa s = 1 ∨ sa s = 3 ∨ sa s = 5)
    (obb : ∀ v w, sb v + 2 ≤ sb w → D.b v < D.b w) (oaa : ∀ s t, sa s + 2 ≤ sa t → D.a s < D.a t)
    (oba : ∀ v s, sb v + 2 ≤ sa s → D.b v < D.a s) (oab : ∀ v s, sa s + 2 ≤ sb v → D.a s < D.b v)
    {v w : Fin n} (hv : v ≠ w) {s t : Fin m} (hs : s ≠ t) :
    0 ≤ kr D s t v w + kr D t s v w + (bi (LB D sb v w) + bi (LB D sb w v)) * (bi (LA D sa s t) + bi (LA D sa t s))
      - bi (LB D sb v w) * bi (Nat.beq (WB D sb sa v w s) (WB D sb sa v w t)) - bi (LB D sb w v) * bi (Nat.beq (WB D sb sa w v s) (WB D sb sa w v t))
      - bi (LA D sa s t) * bi (Nat.beq (WA D sb sa s t v) (WA D sb sa s t w)) - bi (LA D sa t s) * bi (Nat.beq (WA D sb sa t s v) (WA D sb sa t s w))
      - (QQ D sb sa v s w t + QQ D sb sa v t w s + QQ D sb sa w s v t + QQ D sb sa w t v s)
      + 2 * bi (DX D sb sa v s w t) + 2 * bi (DX D sb sa v t w s) - bi (DP D sb sa v s w t) - bi (DP D sb sa v t w s)
      - (bi (SR D sb sa v w s t) + bi (SR D sb sa v w t s) + bi (SR D sb sa w v s t) + bi (SR D sb sa w v t s))
      - (bi (SL D sb sa v w s t) + bi (SL D sb sa v w t s) + bi (SL D sb sa w v s t) + bi (SL D sb sa w v t s)) := by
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
      + wh (DX D sb sa v s w t) 2 + wh (DX D sb sa v t w s) 2 - bi (DP D sb sa v s w t) - bi (DP D sb sa v t w s)
      - (bi (nR (gb sb v) (ga sa s) (ga sa t) (IV D sb sa v s) (IV D sb sa v t) (IV D sb sa w s) (IV D sb sa w t) (LB D sb v w) (LA D sa s t) (off D sb sa v t) (off D sb sa v s) (off D sb sa w t))
        + bi (nR (gb sb v) (ga sa t) (ga sa s) (IV D sb sa v t) (IV D sb sa v s) (IV D sb sa w t) (IV D sb sa w s) (LB D sb v w) (lefA (sa t) (sa s) (!decide (D.a s < D.a t))) (off D sb sa v s) (off D sb sa v t) (off D sb sa w s))
        + bi (nR (gb sb w) (ga sa s) (ga sa t) (IV D sb sa w s) (IV D sb sa w t) (IV D sb sa v s) (IV D sb sa v t) (lefB (sb w) (sb v) (!decide (D.b v < D.b w))) (LA D sa s t) (off D sb sa w t) (off D sb sa w s) (off D sb sa v t))
        + bi (nR (gb sb w) (ga sa t) (ga sa s) (IV D sb sa w t) (IV D sb sa w s) (IV D sb sa v t) (IV D sb sa v s) (lefB (sb w) (sb v) (!decide (D.b v < D.b w))) (lefA (sa t) (sa s) (!decide (D.a s < D.a t))) (off D sb sa w s) (off D sb sa w t) (off D sb sa v s)))
      - (bi (nL (gb sb v) (ga sa s) (ga sa t) (IV D sb sa v s) (IV D sb sa v t) (IV D sb sa w s) (IV D sb sa w t) (LB D sb v w) (LA D sa s t) (off D sb sa w s) (off D sb sa v s) (off D sb sa w t))
        + bi (nL (gb sb v) (ga sa t) (ga sa s) (IV D sb sa v t) (IV D sb sa v s) (IV D sb sa w t) (IV D sb sa w s) (LB D sb v w) (lefA (sa t) (sa s) (!decide (D.a s < D.a t))) (off D sb sa w t) (off D sb sa v t) (off D sb sa w s))
        + bi (nL (gb sb w) (ga sa s) (ga sa t) (IV D sb sa w s) (IV D sb sa w t) (IV D sb sa v s) (IV D sb sa v t) (lefB (sb w) (sb v) (!decide (D.b v < D.b w))) (LA D sa s t) (off D sb sa v s) (off D sb sa w s) (off D sb sa v t))
        + bi (nL (gb sb w) (ga sa t) (ga sa s) (IV D sb sa w t) (IV D sb sa w s) (IV D sb sa v t) (IV D sb sa v s) (lefB (sb w) (sb v) (!decide (D.b v < D.b w))) (lefA (sa t) (sa s) (!decide (D.a s < D.a t))) (off D sb sa v t) (off D sb sa w t) (off D sb sa v s))) :=
    ineqN_nonneg (rb v) (rb w) (ra s) (ra t) ok (off_lt D sb sa v s) (off_lt D sb sa v t) (off_lt D sb sa w s) (off_lt D sb sa w t)
  rw [c1, c2, LB_rev hv, LA_rev hs, wh_bi, wh_bi, bi_and, bi_and, bi_and, bi_and] at h
  exact h

theorem pointN_all (rb : ∀ v, sb v = 0 ∨ sb v = 2 ∨ sb v = 4 ∨ sb v = 6) (ra : ∀ s, sa s = 1 ∨ sa s = 3 ∨ sa s = 5)
    (obb : ∀ v w, sb v + 2 ≤ sb w → D.b v < D.b w) (oaa : ∀ s t, sa s + 2 ≤ sa t → D.a s < D.a t)
    (oba : ∀ v s, sb v + 2 ≤ sa s → D.b v < D.a s) (oab : ∀ v s, sa s + 2 ≤ sb v → D.a s < D.b v) (v w : Fin n) (s t : Fin m) :
    0 ≤ kr D s t v w + kr D t s v w + (bi (LB D sb v w) + bi (LB D sb w v)) * (bi (LA D sa s t) + bi (LA D sa t s))
      - bi (LB D sb v w) * CB D sb sa v w s t - bi (LB D sb w v) * CB D sb sa w v s t - bi (LA D sa s t) * CA D sb sa v w s t - bi (LA D sa t s) * CA D sb sa v w t s
      - (NQ D sb sa v w s t + NQ D sb sa v w t s + NQ D sb sa w v s t + NQ D sb sa w v t s)
      + 2 * bi (DX D sb sa v s w t) + 2 * bi (DX D sb sa v t w s) - bi (DP D sb sa v s w t) - bi (DP D sb sa v t w s)
      - (bi (SR D sb sa v w s t) + bi (SR D sb sa v w t s) + bi (SR D sb sa w v s t) + bi (SR D sb sa w v t s))
      - (bi (SL D sb sa v w s t) + bi (SL D sb sa v w t s) + bi (SL D sb sa w v s t) + bi (SL D sb sa w v t s)) := by
  have ob := ord_b (D := D) rb
  have oa := ord_a (D := D) ra
  have k1 : 0 ≤ kr D s t v w := (ch_bound _ _ _ _ _).1
  have k2 : 0 ≤ kr D t s v w := (ch_bound _ _ _ _ _).1
  have t1 := Int.mul_nonneg (Int.add_nonneg (bi_nonneg (LB D sb v w)) (bi_nonneg (LB D sb w v))) (Int.add_nonneg (bi_nonneg (LA D sa s t)) (bi_nonneg (LA D sa t s)))
  have o1 := bi_nonneg (DX D sb sa v s w t)
  have o2 := bi_nonneg (DX D sb sa v t w s)
  have z1 : ∀ (v : Fin n) (s t : Fin m), SR D sb sa v v s t = false := fun v s t => by unfold SR; exact nR_b (ob.irr v)
  have z2 : ∀ (v : Fin n) (s t : Fin m), SL D sb sa v v s t = false := fun v s t => by unfold SL; exact nL_b (ob.irr v)
  have z3 : ∀ (v w : Fin n) (s : Fin m), SR D sb sa v w s s = false := fun v w s => by unfold SR; exact nR_a (oa.irr s)
  have z4 : ∀ (v w : Fin n) (s : Fin m), SL D sb sa v w s s = false := fun v w s => by unfold SL; exact nL_a (oa.irr s)
  have z5 : ∀ (v : Fin n) (s t : Fin m), DP D sb sa v s v t = false := fun v s t => dbB_same rfl
  have z6 : ∀ (v w : Fin n) (s : Fin m), DP D sb sa v s w s = false := fun v w s => dbB_opp (gb_lt sb v) (gb_lt sb w)
  unfold CB CA NQ
  by_cases hv : v = w
  · subst hv
    rw [ne_same, ob.irr, z1, z1, z2, z2, z5, z5, bi_false (p := false) rfl]
    simp only [Int.zero_mul, Int.mul_zero]
    rw [ob.irr, bi_false (p := false) rfl] at t1
    omega
  · by_cases hs : s = t
    · subst hs
      rw [ne_same, oa.irr, z3, z3, z4, z4, z6, bi_false (p := false) rfl]
      simp only [Int.zero_mul, Int.mul_zero]
      rw [oa.irr, bi_false (p := false) rfl] at t1
      omega
    · have h := pointN rb ra obb oaa oba oab hv hs
      rw [ne_diff hv, ne_diff hs, ne_comm w v, ne_comm t s, ne_diff hv, ne_diff hs]
      simp only [Int.one_mul]
      exact h

/-- **The sum of the local inequality with additional terms.** -/
theorem collectN (rb : ∀ v, sb v = 0 ∨ sb v = 2 ∨ sb v = 4 ∨ sb v = 6) (ra : ∀ s, sa s = 1 ∨ sa s = 3 ∨ sa s = 5)
    (obb : ∀ v w, sb v + 2 ≤ sb w → D.b v < D.b w) (oaa : ∀ s t, sa s + 2 ≤ sa t → D.a s < D.a t)
    (oba : ∀ v s, sb v + 2 ≤ sa s → D.b v < D.a s) (oab : ∀ v s, sa s + 2 ≤ sb v → D.a s < D.b v) :
    2 * (su fun v => su fun w => bi (LB D sb v w) * su fun s => su fun t => CB D sb sa v w s t) + 2 * (su fun s => su fun t => bi (LA D sa s t) * su fun v => su fun w => CA D sb sa v w s t)
      + 4 * Q4 (NQ D sb sa) + 2 * Q4 (fun v w s t => bi (DP D sb sa v s w t)) + 4 * Q4 (fun v w s t => bi (SR D sb sa v w s t)) + 4 * Q4 (fun v w s t => bi (SL D sb sa v w s t)) ≤
      4 * (crossings D : Int) + 4 * (NB D sb * NA D sa) + 4 * Q4 fun v w s t => bi (DX D sb sa v s w t) := by
  have h : 0 ≤ Q4 fun v w s t => kr D s t v w + kr D t s v w + (bi (LB D sb v w) + bi (LB D sb w v)) * (bi (LA D sa s t) + bi (LA D sa t s))
      - bi (LB D sb v w) * CB D sb sa v w s t - bi (LB D sb w v) * CB D sb sa w v s t - bi (LA D sa s t) * CA D sb sa v w s t - bi (LA D sa t s) * CA D sb sa v w t s
      - (NQ D sb sa v w s t + NQ D sb sa v w t s + NQ D sb sa w v s t + NQ D sb sa w v t s)
      + 2 * bi (DX D sb sa v s w t) + 2 * bi (DX D sb sa v t w s) - bi (DP D sb sa v s w t) - bi (DP D sb sa v t w s)
      - (bi (SR D sb sa v w s t) + bi (SR D sb sa v w t s) + bi (SR D sb sa w v s t) + bi (SR D sb sa w v t s))
      - (bi (SL D sb sa v w s t) + bi (SL D sb sa v w t s) + bi (SL D sb sa w v s t) + bi (SL D sb sa w v t s)) :=
    su_nonneg fun v => su_nonneg fun w => su_nonneg fun s => su_nonneg fun t => pointN_all rb ra obb oaa oba oab v w s t
  rw [q4_sub, q4_sub, q4_sub, q4_sub, q4_add, q4_add, q4_sub, q4_sub, q4_sub, q4_sub, q4_sub, q4_add, q4_add, q4_add, q4_add, q4_add, q4_smul, q4_smul, q4_add, q4_add, q4_add, q4_add, q4_add, q4_add] at h
  have sym : ∀ F : Fin n → Fin n → Fin m → Fin m → Int, Q4 (fun v w s t => F v w t s) = Q4 F ∧ Q4 (fun v w s t => F w v s t) = Q4 F ∧ Q4 (fun v w s t => F w v t s) = Q4 F := fun F =>
    ⟨q4_a F, q4_b F, (q4_b fun v w s t => F v w t s).trans (q4_a F)⟩
  have r1 := sym fun v w s t => bi (SR D sb sa v w s t)
  have r2 := sym fun v w s t => bi (SL D sb sa v w s t)
  have r3 := q4_a fun v w s t => bi (DP D sb sa v s w t)
  have e1 := q4_kr (D := D)
  have e2 := (q4_a fun v w s t => kr D s t v w).trans e1
  have e3 : Q4 (fun v w s t => (bi (LB D sb v w) + bi (LB D sb w v)) * (bi (LA D sa s t) + bi (LA D sa t s))) = 4 * (NB D sb * NA D sa) := by
    rw [q4_mul (fun v w => bi (LB D sb v w) + bi (LB D sb w v)) fun s t => bi (LA D sa s t) + bi (LA D sa t s)]
    have g1 : (su fun v => su fun w => bi (LB D sb v w) + bi (LB D sb w v)) = 2 * NB D sb := by
      rw [su_congr fun v => su_add _ _, su_add, su_comm fun v w => bi (LB D sb w v)]
      show NB D sb + NB D sb = _
      omega
    have g2 : (su fun s => su fun t => bi (LA D sa s t) + bi (LA D sa t s)) = 2 * NA D sa := by
      rw [su_congr fun v => su_add _ _, su_add, su_comm fun s t => bi (LA D sa t s)]
      show NA D sa + NA D sa = _
      omega
    rw [g1, g2]; grind
  have e4 := q4_fst (fun v w => bi (LB D sb v w)) (CB D sb sa)
  have e5 := (q4_b fun v w s t => bi (LB D sb v w) * CB D sb sa v w s t).trans e4
  have e6 := q4_snd (fun s t => bi (LA D sa s t)) (CA D sb sa)
  have e7 := (q4_a fun v w s t => bi (LA D sa s t) * CA D sb sa v w s t).trans e6
  have e8 := q4_a (NQ D sb sa)
  have e9 := q4_b (NQ D sb sa)
  have e10 := (q4_b fun v w s t => NQ D sb sa v w t s).trans e8
  have e12 := q4_a fun v w s t => bi (DX D sb sa v s w t)
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e12, r1.1, r1.2.1, r1.2.2, r2.1, r2.2.1, r2.2.2, r3] at h
  have e13 : Q4 (NQ D sb sa) = Q4 fun v w s t => NQ D sb sa v w s t := rfl
  omega
end
end BookCrossing.Stable
