import BookCrossing.Value.Point
/-!
# The sharper local inequality, summed over all pairs of vertices
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem kap_eq {j : Nat} (hj : j < 3) (i f i' f' : Nat) : kap j i f j i' f' = 0 := by
  have h1 : Nat.beq j (pl j 1) = false := by rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> rfl
  have h2 : Nat.beq j (pl j 2) = false := by rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> rfl
  unfold kap good
  rw [h1, h2, Nat.beq_refl]
  cases dbS j i f j i' f' <;> cases Nat.beq f 2 <;> cases Nat.beq f 1 <;> rfl
theorem kap_eq' {j k : Nat} (hj : j < 3) (hk : k < 3) (i f f' : Nat) : kap j i f k i f' = 0 := by
  by_cases h : j = k
  · subst h; exact kap_eq hj _ _ _ _
  · have e : dbS j i f k i f' = false := by
      cases g : dbS j i f k i f'
      · rfl
      · unfold dbS at g
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at g
        have g1 := beq_iff.1 g.1.1
        have g2 := beq_iff.1 g.2.1
        have g1 : i = (j + 1) % 3 := g1
        have g2 : i = (k + 1) % 3 := g2
        omega
    unfold kap
    rw [e]; rfl

section
variable {m n : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
theorem kp_b (v : Fin n) (s t : Fin m) : KP D sb sa v s v t = 0 := kap_eq (gb_lt sb v) _ _ _ _
theorem kp_a (v w : Fin n) (s : Fin m) : KP D sb sa v s w s = 0 := kap_eq' (gb_lt sb v) (gb_lt sb w) _ _ _
theorem sz_b (ob : Ord (gb sb) (LB D sb)) (v : Fin n) (s t : Fin m) : SZ D sb sa v v s t = 0 := by unfold SZ; rw [ob.irr]; rfl
theorem sz_a (oa : Ord (ga sa) (LA D sa)) (v w : Fin n) (s : Fin m) : SZ D sb sa v w s s = 0 := by unfold SZ; rw [oa.irr, Bool.and_false]; rfl

theorem point2_all (rb : ∀ v, sb v = 0 ∨ sb v = 2 ∨ sb v = 4 ∨ sb v = 6) (ra : ∀ s, sa s = 1 ∨ sa s = 3 ∨ sa s = 5)
    (obb : ∀ v w, sb v + 2 ≤ sb w → D.b v < D.b w) (oaa : ∀ s t, sa s + 2 ≤ sa t → D.a s < D.a t)
    (oba : ∀ v s, sb v + 2 ≤ sa s → D.b v < D.a s) (oab : ∀ v s, sa s + 2 ≤ sb v → D.a s < D.b v) (v w : Fin n) (s t : Fin m) :
    0 ≤ kr D s t v w + kr D t s v w + (bi (LB D sb v w) + bi (LB D sb w v)) * (bi (LA D sa s t) + bi (LA D sa t s))
      - bi (LB D sb v w) * CB D sb sa v w s t - bi (LB D sb w v) * CB D sb sa w v s t - bi (LA D sa s t) * CA D sb sa v w s t - bi (LA D sa t s) * CA D sb sa v w t s
      - (NQ D sb sa v w s t + NQ D sb sa v w t s + NQ D sb sa w v s t + NQ D sb sa w v t s)
      + KP D sb sa v s w t + KP D sb sa v t w s - (SZ D sb sa v w s t + SZ D sb sa w v s t + SZ D sb sa v w t s + SZ D sb sa w v t s) := by
  have ob := ord_b (D := D) rb
  have oa := ord_a (D := D) ra
  have k1 : 0 ≤ kr D s t v w := (ch_bound _ _ _ _ _).1
  have k2 : 0 ≤ kr D t s v w := (ch_bound _ _ _ _ _).1
  have t1 := Int.mul_nonneg (Int.add_nonneg (bi_nonneg (LB D sb v w)) (bi_nonneg (LB D sb w v))) (Int.add_nonneg (bi_nonneg (LA D sa s t)) (bi_nonneg (LA D sa t s)))
  unfold CB CA NQ
  by_cases hv : v = w
  · subst hv
    rw [ne_same, ob.irr, bi_false rfl, kp_b, kp_b, sz_b ob, sz_b ob]
    simp only [Int.zero_mul, Int.mul_zero]
    rw [ob.irr, bi_false rfl] at t1
    omega
  · by_cases hs : s = t
    · subst hs
      rw [ne_same, oa.irr, bi_false rfl, kp_a, sz_a oa, sz_a oa]
      simp only [Int.zero_mul, Int.mul_zero]
      rw [oa.irr, bi_false rfl] at t1
      omega
    · have h := point2 rb ra obb oaa oba oab hv hs
      rw [ne_diff hv, ne_diff hs, ne_comm w v, ne_comm t s, ne_diff hv, ne_diff hs]
      simp only [Int.one_mul]
      exact h

/-- **The sum of the sharper local inequality.** -/
theorem collect2 (rb : ∀ v, sb v = 0 ∨ sb v = 2 ∨ sb v = 4 ∨ sb v = 6) (ra : ∀ s, sa s = 1 ∨ sa s = 3 ∨ sa s = 5)
    (obb : ∀ v w, sb v + 2 ≤ sb w → D.b v < D.b w) (oaa : ∀ s t, sa s + 2 ≤ sa t → D.a s < D.a t)
    (oba : ∀ v s, sb v + 2 ≤ sa s → D.b v < D.a s) (oab : ∀ v s, sa s + 2 ≤ sb v → D.a s < D.b v) :
    2 * (su fun v => su fun w => bi (LB D sb v w) * su fun s => su fun t => CB D sb sa v w s t) + 2 * (su fun s => su fun t => bi (LA D sa s t) * su fun v => su fun w => CA D sb sa v w s t)
      + 4 * Q4 (NQ D sb sa) + 4 * Q4 (SZ D sb sa) ≤ 4 * (crossings D : Int) + 4 * (NB D sb * NA D sa) + 2 * Q4 fun v w s t => KP D sb sa v s w t := by
  have h : 0 ≤ Q4 fun v w s t => kr D s t v w + kr D t s v w + (bi (LB D sb v w) + bi (LB D sb w v)) * (bi (LA D sa s t) + bi (LA D sa t s))
      - bi (LB D sb v w) * CB D sb sa v w s t - bi (LB D sb w v) * CB D sb sa w v s t - bi (LA D sa s t) * CA D sb sa v w s t - bi (LA D sa t s) * CA D sb sa v w t s
      - (NQ D sb sa v w s t + NQ D sb sa v w t s + NQ D sb sa w v s t + NQ D sb sa w v t s)
      + KP D sb sa v s w t + KP D sb sa v t w s - (SZ D sb sa v w s t + SZ D sb sa w v s t + SZ D sb sa v w t s + SZ D sb sa w v t s) :=
    su_nonneg fun v => su_nonneg fun w => su_nonneg fun s => su_nonneg fun t => point2_all rb ra obb oaa oba oab v w s t
  rw [q4_sub, q4_add, q4_add, q4_sub, q4_sub, q4_sub, q4_sub, q4_sub, q4_add, q4_add, q4_add, q4_add, q4_add, q4_add, q4_add, q4_add] at h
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
  have e11 := q4_a fun v w s t => KP D sb sa v s w t
  have e12 := q4_a (SZ D sb sa)
  have e13 := q4_b (SZ D sb sa)
  have e14 := (q4_b fun v w s t => SZ D sb sa v w t s).trans e12
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14] at h
  have e15 : Q4 (NQ D sb sa) = Q4 fun v w s t => NQ D sb sa v w s t := rfl
  have e16 : Q4 (SZ D sb sa) = Q4 fun v w s t => SZ D sb sa v w s t := rfl
  have e17 : (Q4 fun v w s => KP D sb sa v s w) = Q4 fun v w s t => KP D sb sa v s w t := rfl
  omega
end
end BookCrossing.Stable
