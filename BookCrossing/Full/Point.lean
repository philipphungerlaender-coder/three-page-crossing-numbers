import BookCrossing.Full.LocalCheck0
import BookCrossing.Full.LocalCheck1
import BookCrossing.Stable.Collect
/-!
# The sharper local inequality for a drawing, and its sum over all pairs of vertices
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem okX_all {sv sw : Nat} (hv : sv = 0 ∨ sv = 2 ∨ sv = 4 ∨ sv = 6) (hw : sw = 0 ∨ sw = 2 ∨ sw = 4 ∨ sw = 6) : okX sv sw = true := by
  rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl
  · exact locX_00
  · exact locX_02
  · exact locX_04
  · exact locX_06
  · exact locX_20
  · exact locX_22
  · exact locX_24
  · exact locX_26
  · exact locX_40
  · exact locX_42
  · exact locX_44
  · exact locX_46
  · exact locX_60
  · exact locX_62
  · exact locX_64
  · exact locX_66
theorem ineqX_nonneg {sv sw ss st : Nat} (hv : sv = 0 ∨ sv = 2 ∨ sv = 4 ∨ sv = 6) (hw : sw = 0 ∨ sw = 2 ∨ sw = 4 ∨ sw = 6) (hs : ss = 1 ∨ ss = 3 ∨ ss = 5) (ht : st = 1 ∨ st = 3 ∨ st = 5)
    {vw s_t vs vt ws wt : Bool} (h : okL sv sw ss st vw s_t vs vt ws wt = true) {f1 f2 f3 f4 : Nat} (h1 : f1 < 3) (h2 : f2 < 3) (h3 : f3 < 3) (h4 : f4 < 3) :
    0 ≤ ineqX sv sw ss st vw s_t vs vt ws wt f1 f2 f3 f4 := by
  have a0 := okX_all hv hw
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

section
variable {m n : Nat} (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat)
/-- the pair of the edges `v s` and `w t` needs a correction term -/
def DX (v : Fin n) (s : Fin m) (w : Fin n) (t : Fin m) : Bool := dbX (gb sb v) (ga sa s) (off D sb sa v s) (gb sb w) (ga sa t) (off D sb sa w t)
variable {D sb sa}
/-- **The sharper local inequality.** -/
theorem pointX (rb : ∀ v, sb v = 0 ∨ sb v = 2 ∨ sb v = 4 ∨ sb v = 6) (ra : ∀ s, sa s = 1 ∨ sa s = 3 ∨ sa s = 5)
    (obb : ∀ v w, sb v + 2 ≤ sb w → D.b v < D.b w) (oaa : ∀ s t, sa s + 2 ≤ sa t → D.a s < D.a t)
    (oba : ∀ v s, sb v + 2 ≤ sa s → D.b v < D.a s) (oab : ∀ v s, sa s + 2 ≤ sb v → D.a s < D.b v)
    {v w : Fin n} (hv : v ≠ w) {s t : Fin m} (hs : s ≠ t) :
    0 ≤ kr D s t v w + kr D t s v w + (bi (LB D sb v w) + bi (LB D sb w v)) * (bi (LA D sa s t) + bi (LA D sa t s))
      - bi (LB D sb v w) * bi (Nat.beq (WB D sb sa v w s) (WB D sb sa v w t)) - bi (LB D sb w v) * bi (Nat.beq (WB D sb sa w v s) (WB D sb sa w v t))
      - bi (LA D sa s t) * bi (Nat.beq (WA D sb sa s t v) (WA D sb sa s t w)) - bi (LA D sa t s) * bi (Nat.beq (WA D sb sa t s v) (WA D sb sa t s w))
      - (QQ D sb sa v s w t + QQ D sb sa v t w s + QQ D sb sa w s v t + QQ D sb sa w t v s)
      + 2 * bi (DX D sb sa v s w t) + 2 * bi (DX D sb sa v t w s) := by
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
      + wh (DX D sb sa v s w t) 2 + wh (DX D sb sa v t w s) 2 :=
    ineqX_nonneg (rb v) (rb w) (ra s) (ra t) ok (off_lt D sb sa v s) (off_lt D sb sa v t) (off_lt D sb sa w s) (off_lt D sb sa w t)
  rw [c1, c2, LB_rev hv, LA_rev hs, wh_bi, wh_bi, bi_and, bi_and, bi_and, bi_and] at h
  exact h

theorem pointX_all (rb : ∀ v, sb v = 0 ∨ sb v = 2 ∨ sb v = 4 ∨ sb v = 6) (ra : ∀ s, sa s = 1 ∨ sa s = 3 ∨ sa s = 5)
    (obb : ∀ v w, sb v + 2 ≤ sb w → D.b v < D.b w) (oaa : ∀ s t, sa s + 2 ≤ sa t → D.a s < D.a t)
    (oba : ∀ v s, sb v + 2 ≤ sa s → D.b v < D.a s) (oab : ∀ v s, sa s + 2 ≤ sb v → D.a s < D.b v) (v w : Fin n) (s t : Fin m) :
    0 ≤ kr D s t v w + kr D t s v w + (bi (LB D sb v w) + bi (LB D sb w v)) * (bi (LA D sa s t) + bi (LA D sa t s))
      - bi (LB D sb v w) * CB D sb sa v w s t - bi (LB D sb w v) * CB D sb sa w v s t - bi (LA D sa s t) * CA D sb sa v w s t - bi (LA D sa t s) * CA D sb sa v w t s
      - (NQ D sb sa v w s t + NQ D sb sa v w t s + NQ D sb sa w v s t + NQ D sb sa w v t s)
      + 2 * bi (DX D sb sa v s w t) + 2 * bi (DX D sb sa v t w s) := by
  have ob := ord_b (D := D) rb
  have oa := ord_a (D := D) ra
  have k1 : 0 ≤ kr D s t v w := (ch_bound _ _ _ _ _).1
  have k2 : 0 ≤ kr D t s v w := (ch_bound _ _ _ _ _).1
  have t1 := Int.mul_nonneg (Int.add_nonneg (bi_nonneg (LB D sb v w)) (bi_nonneg (LB D sb w v))) (Int.add_nonneg (bi_nonneg (LA D sa s t)) (bi_nonneg (LA D sa t s)))
  have o1 := bi_nonneg (DX D sb sa v s w t)
  have o2 := bi_nonneg (DX D sb sa v t w s)
  unfold CB CA NQ
  by_cases hv : v = w
  · subst hv
    rw [ne_same, ob.irr, bi_false (p := false) rfl]
    simp only [Int.zero_mul, Int.mul_zero]
    rw [ob.irr, bi_false (p := false) rfl] at t1
    omega
  · by_cases hs : s = t
    · subst hs
      rw [ne_same, oa.irr, bi_false (p := false) rfl]
      simp only [Int.zero_mul, Int.mul_zero]
      rw [oa.irr, bi_false (p := false) rfl] at t1
      omega
    · have h := pointX rb ra obb oaa oba oab hv hs
      rw [ne_diff hv, ne_diff hs, ne_comm w v, ne_comm t s, ne_diff hv, ne_diff hs]
      simp only [Int.one_mul]
      exact h

/-- **The sum of the sharper local inequality.** -/
theorem collectX (rb : ∀ v, sb v = 0 ∨ sb v = 2 ∨ sb v = 4 ∨ sb v = 6) (ra : ∀ s, sa s = 1 ∨ sa s = 3 ∨ sa s = 5)
    (obb : ∀ v w, sb v + 2 ≤ sb w → D.b v < D.b w) (oaa : ∀ s t, sa s + 2 ≤ sa t → D.a s < D.a t)
    (oba : ∀ v s, sb v + 2 ≤ sa s → D.b v < D.a s) (oab : ∀ v s, sa s + 2 ≤ sb v → D.a s < D.b v) :
    2 * (su fun v => su fun w => bi (LB D sb v w) * su fun s => su fun t => CB D sb sa v w s t) + 2 * (su fun s => su fun t => bi (LA D sa s t) * su fun v => su fun w => CA D sb sa v w s t)
      + 4 * Q4 (NQ D sb sa) ≤ 4 * (crossings D : Int) + 4 * (NB D sb * NA D sa) + 4 * Q4 fun v w s t => bi (DX D sb sa v s w t) := by
  have h : 0 ≤ Q4 fun v w s t => kr D s t v w + kr D t s v w + (bi (LB D sb v w) + bi (LB D sb w v)) * (bi (LA D sa s t) + bi (LA D sa t s))
      - bi (LB D sb v w) * CB D sb sa v w s t - bi (LB D sb w v) * CB D sb sa w v s t - bi (LA D sa s t) * CA D sb sa v w s t - bi (LA D sa t s) * CA D sb sa v w t s
      - (NQ D sb sa v w s t + NQ D sb sa v w t s + NQ D sb sa w v s t + NQ D sb sa w v t s)
      + 2 * bi (DX D sb sa v s w t) + 2 * bi (DX D sb sa v t w s) :=
    su_nonneg fun v => su_nonneg fun w => su_nonneg fun s => su_nonneg fun t => pointX_all rb ra obb oaa oba oab v w s t
  rw [q4_add, q4_add, q4_sub, q4_sub, q4_sub, q4_sub, q4_sub, q4_add, q4_add, q4_add, q4_add, q4_add, q4_smul, q4_smul] at h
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
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e12] at h
  have e13 : Q4 (NQ D sb sa) = Q4 fun v w s t => NQ D sb sa v w s t := rfl
  omega
end
end BookCrossing.Stable
