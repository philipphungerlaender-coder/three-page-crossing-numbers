import BookCrossing.Quad.Terms
/-!
# The inequality for two vertices of each part, summed over all vertices
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {m n : Nat} (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat)
/-- the terms of the wrong edges and of the pairs in the wrong order -/
def NQ (v w : Fin n) (s t : Fin m) : Int := ne v w * (ne s t * PS (IV D sb sa) (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) v s w t)
/-- number of pairs of vertices in the same group -/
def NB : Int := su fun v => su fun w => bi (LB D sb v w)
def NA : Int := su fun s => su fun t => bi (LA D sa s t)

variable {D sb sa}
theorem q4_kr : Q4 (fun v w s t => kr D s t v w) = 2 * (crossings D : Int) := by
  rw [q4_out]; exact two_crossings D
theorem pointQ_all (rb : ∀ v, sb v = 0 ∨ sb v = 2 ∨ sb v = 4 ∨ sb v = 6) (ra : ∀ s, sa s = 1 ∨ sa s = 3 ∨ sa s = 5)
    (obb : ∀ v w, sb v + 2 ≤ sb w → D.b v < D.b w) (oaa : ∀ s t, sa s + 2 ≤ sa t → D.a s < D.a t)
    (oba : ∀ v s, sb v + 2 ≤ sa s → D.b v < D.a s) (oab : ∀ v s, sa s + 2 ≤ sb v → D.a s < D.b v) (v w : Fin n) (s t : Fin m) :
    0 ≤ kr D s t v w + kr D t s v w + (bi (LB D sb v w) + bi (LB D sb w v)) * (bi (LA D sa s t) + bi (LA D sa t s))
      - bi (LB D sb v w) * CB D sb sa v w s t - bi (LB D sb w v) * CB D sb sa w v s t - bi (LA D sa s t) * CA D sb sa v w s t - bi (LA D sa t s) * CA D sb sa v w t s
      - (NQ D sb sa v w s t + NQ D sb sa v w t s + NQ D sb sa w v s t + NQ D sb sa w v t s)
      + 2 * bi (DX D sb sa v s w t) + 2 * bi (DX D sb sa v t w s) - bi (DP D sb sa v s w t) - bi (DP D sb sa v t w s)
      - (bi (SR D sb sa v w s t) + bi (SR D sb sa v w t s) + bi (SR D sb sa w v s t) + bi (SR D sb sa w v t s))
      - (bi (SL D sb sa v w s t) + bi (SL D sb sa v w t s) + bi (SL D sb sa w v s t) + bi (SL D sb sa w v t s))
      - (EX D sb sa v w s t + EX D sb sa v w t s + EX D sb sa w v s t + EX D sb sa w v t s) := by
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
  have z7 : ∀ (v : Fin n) (s t : Fin m), EX D sb sa v v s t = 0 := fun v s t => by unfold EX; rw [ob.irr v]; exact exS_b
  have z8 : ∀ (v w : Fin n) (s : Fin m), EX D sb sa v w s s = 0 := fun v w s => by unfold EX; rw [oa.irr s]; exact exS_a (gb_lt sb v)
  unfold CB CA NQ
  by_cases hv : v = w
  · subst hv
    rw [ne_same, ob.irr, z1, z1, z2, z2, z5, z5, z7, z7, bi_false (p := false) rfl]
    simp only [Int.zero_mul, Int.mul_zero]
    rw [ob.irr, bi_false (p := false) rfl] at t1
    omega
  · by_cases hs : s = t
    · subst hs
      rw [ne_same, oa.irr, z3, z3, z4, z4, z6, z8, z8, bi_false (p := false) rfl]
      simp only [Int.zero_mul, Int.mul_zero]
      rw [oa.irr, bi_false (p := false) rfl] at t1
      omega
    · have h := pointQ rb ra obb oaa oba oab hv hs
      rw [ne_diff hv, ne_diff hs, ne_comm w v, ne_comm t s, ne_diff hv, ne_diff hs]
      simp only [Int.one_mul]
      exact h

/-- **The sum of the local inequality with additional terms.** -/
theorem collectQ (rb : ∀ v, sb v = 0 ∨ sb v = 2 ∨ sb v = 4 ∨ sb v = 6) (ra : ∀ s, sa s = 1 ∨ sa s = 3 ∨ sa s = 5)
    (obb : ∀ v w, sb v + 2 ≤ sb w → D.b v < D.b w) (oaa : ∀ s t, sa s + 2 ≤ sa t → D.a s < D.a t)
    (oba : ∀ v s, sb v + 2 ≤ sa s → D.b v < D.a s) (oab : ∀ v s, sa s + 2 ≤ sb v → D.a s < D.b v) :
    2 * (su fun v => su fun w => bi (LB D sb v w) * su fun s => su fun t => CB D sb sa v w s t) + 2 * (su fun s => su fun t => bi (LA D sa s t) * su fun v => su fun w => CA D sb sa v w s t)
      + 4 * Q4 (NQ D sb sa) + 2 * Q4 (fun v w s t => bi (DP D sb sa v s w t)) + 4 * Q4 (fun v w s t => bi (SR D sb sa v w s t)) + 4 * Q4 (fun v w s t => bi (SL D sb sa v w s t)) + 4 * Q4 (EX D sb sa) ≤
      4 * (crossings D : Int) + 4 * (NB D sb * NA D sa) + 4 * Q4 fun v w s t => bi (DX D sb sa v s w t) := by
  have h : 0 ≤ Q4 fun v w s t => kr D s t v w + kr D t s v w + (bi (LB D sb v w) + bi (LB D sb w v)) * (bi (LA D sa s t) + bi (LA D sa t s))
      - bi (LB D sb v w) * CB D sb sa v w s t - bi (LB D sb w v) * CB D sb sa w v s t - bi (LA D sa s t) * CA D sb sa v w s t - bi (LA D sa t s) * CA D sb sa v w t s
      - (NQ D sb sa v w s t + NQ D sb sa v w t s + NQ D sb sa w v s t + NQ D sb sa w v t s)
      + 2 * bi (DX D sb sa v s w t) + 2 * bi (DX D sb sa v t w s) - bi (DP D sb sa v s w t) - bi (DP D sb sa v t w s)
      - (bi (SR D sb sa v w s t) + bi (SR D sb sa v w t s) + bi (SR D sb sa w v s t) + bi (SR D sb sa w v t s))
      - (bi (SL D sb sa v w s t) + bi (SL D sb sa v w t s) + bi (SL D sb sa w v s t) + bi (SL D sb sa w v t s))
      - (EX D sb sa v w s t + EX D sb sa v w t s + EX D sb sa w v s t + EX D sb sa w v t s) :=
    su_nonneg fun v => su_nonneg fun w => su_nonneg fun s => su_nonneg fun t => pointQ_all rb ra obb oaa oba oab v w s t
  rw [q4_sub, q4_sub, q4_sub, q4_sub, q4_sub, q4_add, q4_add, q4_sub, q4_sub, q4_sub, q4_sub, q4_sub, q4_add, q4_add, q4_add, q4_add, q4_add, q4_smul, q4_smul, q4_add, q4_add, q4_add, q4_add, q4_add, q4_add, q4_add, q4_add, q4_add] at h
  have sym : ∀ F : Fin n → Fin n → Fin m → Fin m → Int, Q4 (fun v w s t => F v w t s) = Q4 F ∧ Q4 (fun v w s t => F w v s t) = Q4 F ∧ Q4 (fun v w s t => F w v t s) = Q4 F := fun F =>
    ⟨q4_a F, q4_b F, (q4_b fun v w s t => F v w t s).trans (q4_a F)⟩
  have r1 := sym fun v w s t => bi (SR D sb sa v w s t)
  have r2 := sym fun v w s t => bi (SL D sb sa v w s t)
  have r3 := q4_a fun v w s t => bi (DP D sb sa v s w t)
  have r4 := sym (EX D sb sa)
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
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e12, r1.1, r1.2.1, r1.2.2, r2.1, r2.2.1, r2.2.2, r3, r4.1, r4.2.1, r4.2.2] at h
  have e13 : Q4 (NQ D sb sa) = Q4 fun v w s t => NQ D sb sa v w s t := rfl
  have e14 : Q4 (EX D sb sa) = Q4 fun v w s t => EX D sb sa v w s t := rfl
  omega
theorem ex_nonneg : 0 ≤ Q4 (EX D sb sa) := su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => exS_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _
/-- `collectQ` without the additional terms -/
theorem collect_le (rb : ∀ v, sb v = 0 ∨ sb v = 2 ∨ sb v = 4 ∨ sb v = 6) (ra : ∀ s, sa s = 1 ∨ sa s = 3 ∨ sa s = 5)
    (obb : ∀ v w, sb v + 2 ≤ sb w → D.b v < D.b w) (oaa : ∀ s t, sa s + 2 ≤ sa t → D.a s < D.a t)
    (oba : ∀ v s, sb v + 2 ≤ sa s → D.b v < D.a s) (oab : ∀ v s, sa s + 2 ≤ sb v → D.a s < D.b v) :
    2 * (su fun v => su fun w => bi (LB D sb v w) * su fun s => su fun t => CB D sb sa v w s t) + 2 * (su fun s => su fun t => bi (LA D sa s t) * su fun v => su fun w => CA D sb sa v w s t)
      + 4 * Q4 (NQ D sb sa) ≤ 4 * (crossings D : Int) + 4 * (NB D sb * NA D sa) + 4 * Q4 fun v w s t => bi (DX D sb sa v s w t) := by
  have k := collectQ rb ra obb oaa oba oab
  have k1 := q4_nonneg (F := fun v w s t => DP D sb sa v s w t)
  have k2 := q4_nonneg (F := fun v w s t => SR D sb sa v w s t)
  have k3 := q4_nonneg (F := fun v w s t => SL D sb sa v w s t)
  have k4 := ex_nonneg (D := D) (sb := sb) (sa := sa)
  omega
end
end BookCrossing.Stable
