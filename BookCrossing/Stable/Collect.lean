import BookCrossing.Stable.Wrong
/-!
# The local inequality, summed over all pairs of vertices
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {m n : Nat} (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat)
/-- pairs of vertices with the same letter in the word of `v, w` -/
def CB (v w : Fin n) (s t : Fin m) : Int := ne s t * bi (Nat.beq (WB D sb sa v w s) (WB D sb sa v w t))
/-- pairs of vertices with the same letter in the word of `s, t` -/
def CA (v w : Fin n) (s t : Fin m) : Int := ne v w * bi (Nat.beq (WA D sb sa s t v) (WA D sb sa s t w))
def NQ (v w : Fin n) (s t : Fin m) : Int := ne v w * (ne s t * PS (IV D sb sa) (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) v s w t)
/-- number of pairs of vertices in the same group -/
def NB : Int := su fun v => su fun w => bi (LB D sb v w)
def NA : Int := su fun s => su fun t => bi (LA D sa s t)
/-- number of wrong edges between opposite groups -/
def MM : Int := su fun v => su fun s => bi (OP D sb sa v s)

variable {D sb sa}
theorem point_all (rb : ∀ v, sb v = 0 ∨ sb v = 2 ∨ sb v = 4 ∨ sb v = 6) (ra : ∀ s, sa s = 1 ∨ sa s = 3 ∨ sa s = 5)
    (obb : ∀ v w, sb v + 2 ≤ sb w → D.b v < D.b w) (oaa : ∀ s t, sa s + 2 ≤ sa t → D.a s < D.a t)
    (oba : ∀ v s, sb v + 2 ≤ sa s → D.b v < D.a s) (oab : ∀ v s, sa s + 2 ≤ sb v → D.a s < D.b v) (v w : Fin n) (s t : Fin m) :
    0 ≤ kr D s t v w + kr D t s v w + (bi (LB D sb v w) + bi (LB D sb w v)) * (bi (LA D sa s t) + bi (LA D sa t s))
      - bi (LB D sb v w) * CB D sb sa v w s t - bi (LB D sb w v) * CB D sb sa w v s t - bi (LA D sa s t) * CA D sb sa v w s t - bi (LA D sa t s) * CA D sb sa v w t s
      - (NQ D sb sa v w s t + NQ D sb sa v w t s + NQ D sb sa w v s t + NQ D sb sa w v t s)
      + 2 * (bi (OP D sb sa v s) * bi (OP D sb sa w t)) + 2 * (bi (OP D sb sa v t) * bi (OP D sb sa w s)) := by
  have ob := ord_b (D := D) rb
  have oa := ord_a (D := D) ra
  have k1 : 0 ≤ kr D s t v w := (ch_bound _ _ _ _ _).1
  have k2 : 0 ≤ kr D t s v w := (ch_bound _ _ _ _ _).1
  have t1 := Int.mul_nonneg (Int.add_nonneg (bi_nonneg (LB D sb v w)) (bi_nonneg (LB D sb w v))) (Int.add_nonneg (bi_nonneg (LA D sa s t)) (bi_nonneg (LA D sa t s)))
  have o1 := Int.mul_nonneg (bi_nonneg (OP D sb sa v s)) (bi_nonneg (OP D sb sa w t))
  have o2 := Int.mul_nonneg (bi_nonneg (OP D sb sa v t)) (bi_nonneg (OP D sb sa w s))
  unfold CB CA NQ
  by_cases hv : v = w
  · subst hv
    rw [ne_same, ob.irr, bi_false rfl]
    simp only [Int.zero_mul, Int.mul_zero]
    rw [ob.irr, bi_false rfl] at t1
    omega
  · by_cases hs : s = t
    · subst hs
      rw [ne_same, oa.irr, bi_false rfl]
      simp only [Int.zero_mul, Int.mul_zero]
      rw [oa.irr, bi_false rfl] at t1
      omega
    · have h := point rb ra obb oaa oba oab hv hs
      rw [ne_diff hv, ne_diff hs, ne_comm w v, ne_comm t s, ne_diff hv, ne_diff hs]
      simp only [Int.one_mul]
      exact h

theorem q4_kr : Q4 (fun v w s t => kr D s t v w) = 2 * (crossings D : Int) := by
  rw [q4_out]; exact two_crossings D

/-- **The sum of the local inequality.** -/
theorem collect (rb : ∀ v, sb v = 0 ∨ sb v = 2 ∨ sb v = 4 ∨ sb v = 6) (ra : ∀ s, sa s = 1 ∨ sa s = 3 ∨ sa s = 5)
    (obb : ∀ v w, sb v + 2 ≤ sb w → D.b v < D.b w) (oaa : ∀ s t, sa s + 2 ≤ sa t → D.a s < D.a t)
    (oba : ∀ v s, sb v + 2 ≤ sa s → D.b v < D.a s) (oab : ∀ v s, sa s + 2 ≤ sb v → D.a s < D.b v) :
    2 * (su fun v => su fun w => bi (LB D sb v w) * su fun s => su fun t => CB D sb sa v w s t) + 2 * (su fun s => su fun t => bi (LA D sa s t) * su fun v => su fun w => CA D sb sa v w s t)
      + 4 * Q4 (NQ D sb sa) ≤ 4 * (crossings D : Int) + 4 * (NB D sb * NA D sa) + 4 * (MM D sb sa * MM D sb sa) := by
  have h : 0 ≤ Q4 fun v w s t => kr D s t v w + kr D t s v w + (bi (LB D sb v w) + bi (LB D sb w v)) * (bi (LA D sa s t) + bi (LA D sa t s))
      - bi (LB D sb v w) * CB D sb sa v w s t - bi (LB D sb w v) * CB D sb sa w v s t - bi (LA D sa s t) * CA D sb sa v w s t - bi (LA D sa t s) * CA D sb sa v w t s
      - (NQ D sb sa v w s t + NQ D sb sa v w t s + NQ D sb sa w v s t + NQ D sb sa w v t s)
      + 2 * (bi (OP D sb sa v s) * bi (OP D sb sa w t)) + 2 * (bi (OP D sb sa v t) * bi (OP D sb sa w s)) :=
    su_nonneg fun v => su_nonneg fun w => su_nonneg fun s => su_nonneg fun t => point_all rb ra obb oaa oba oab v w s t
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
  have e11 := q4_pair fun v s => bi (OP D sb sa v s)
  have e12 := (q4_a fun v w s t => bi (OP D sb sa v s) * bi (OP D sb sa w t)).trans e11
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12] at h
  show _ ≤ 4 * (crossings D : Int) + 4 * (NB D sb * NA D sa) + 4 * ((su fun v => su fun s => bi (OP D sb sa v s)) * su fun v => su fun s => bi (OP D sb sa v s))
  have e13 : Q4 (NQ D sb sa) = Q4 fun v w s t => NQ D sb sa v w s t := rfl
  omega
end
end BookCrossing.Stable
