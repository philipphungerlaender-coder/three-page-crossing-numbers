import BookCrossing.Optimal.Reflect
import BookCrossing.Flag.Main
/-!
# In an optimal drawing all vertices of a part have about the same number of crossings

Replace the vertex `q` by a copy of another vertex `r`. The new drawing has at least as many crossings.
-/
namespace BookCrossing.Stable.Star
open BookCrossing
section
variable {m n : Nat} (D : BookDrawing m n 3)

/-- crossings between the edges at `p` and the edges at `p'` -/
def KK (p p' : Fin n) : Int := Su fun i => Su fun j => Flag.kr D i j p p'
theorem kr_nonneg (i j : Fin m) (p p' : Fin n) : 0 ≤ Flag.kr D i j p p' := (Flag.ch_bound _ _ _ _ _).1
theorem kr_le (i j : Fin m) (p p' : Fin n) : Flag.kr D i j p p' ≤ 1 := (Flag.ch_bound _ _ _ _ _).2
theorem KK_nonneg (p p' : Fin n) : 0 ≤ KK D p p' := Su_nonneg fun i => Su_nonneg fun j => kr_nonneg D i j p p'
theorem KK_le (p p' : Fin n) : KK D p p' ≤ (m : Int) * m := by
  refine Int.le_trans (Su_mono fun i => Su_mono fun j => kr_le D i j p p') (Int.le_of_eq ?_)
  rw [Su_ext fun _ => Su_const 1, Su_const]; grind
theorem KK_self (p : Fin n) : KK D p p = 0 := by
  refine (Su_ext fun i => (Su_ext fun j => ?_).trans Su_zero).trans Su_zero
  unfold Flag.kr Flag.ch
  exact ite_eq_right fun h => by have := h.2; unfold Alternate at this; omega
theorem KK_symm (p p' : Fin n) : KK D p p' = KK D p' p := by
  unfold KK
  rw [Su_comm]
  refine Su_ext fun j => Su_ext fun i => ?_
  unfold Flag.kr Flag.ch
  have e : ((D.page i p).val = (D.page j p').val ∧ Alternate (D.a i) (D.b p) (D.a j) (D.b p')) = ((D.page j p').val = (D.page i p).val ∧ Alternate (D.a j) (D.b p') (D.a i) (D.b p)) := by
    refine propext (and_congr eq_comm ?_)
    rw [Flag.alternate_iff, Flag.alternate_iff]
    have := D.ab i p; have := D.ab i p'; have := D.ab j p; have := D.ab j p'; omega
  simp only [e]
theorem sum_KK : (Su fun p => Su fun p' => KK D p p') = 2 * (crossings D : Int) := by
  rw [← Flag.two_crossings D]
  show _ = Su fun i => Su fun j => Su fun p => Su fun p' => Flag.kr D i j p p'
  unfold KK
  have h1 : ∀ p : Fin n, (Su fun p' => Su fun i => Su fun j => Flag.kr D i j p p') = Su fun i => Su fun j => Su fun p' => Flag.kr D i j p p' := by
    intro p
    rw [Su_comm]
    exact Su_ext fun i => Su_comm _
  rw [Su_ext h1, Su_comm]
  exact Su_ext fun i => Su_comm _

/-- the drawing with a copy of `r` instead of `q` -/
def copy (q r : Fin n) : BookDrawing m n 3 where
  a i := 2 * D.a i
  b p := if p = q then 2 * D.b r + 1 else 2 * D.b p
  a_inj i j h := D.a_inj i j (by omega)
  b_inj p p' h := by
    by_cases h1 : p = q <;> by_cases h2 : p' = q
    · rw [h1, h2]
    · rw [ite_eq_left h1, ite_eq_right h2] at h; omega
    · rw [ite_eq_right h1, ite_eq_left h2] at h; omega
    · rw [ite_eq_right h1, ite_eq_right h2] at h; exact D.b_inj p p' (by omega)
  ab i p h := by
    have := D.ab i p
    split at h <;> omega
  page i p := if p = q then D.page i r else D.page i p

theorem copy_KK {q r p p' : Fin n} (h1 : p ≠ q) (h2 : p' ≠ q) : KK (copy D q r) p p' = KK D p p' := by
  refine Su_ext fun i => Su_ext fun j => ?_
  unfold Flag.kr
  show Flag.ch (((if p = q then D.page i r else D.page i p) : Fin 3).val = ((if p' = q then D.page j r else D.page j p') : Fin 3).val) (2 * D.a i) (if p = q then 2 * D.b r + 1 else 2 * D.b p) (2 * D.a j) (if p' = q then 2 * D.b r + 1 else 2 * D.b p') = _
  simp only [ite_eq_right h1, ite_eq_right h2]
  refine Flag.ch_congr _ ?_
  rw [Flag.alternate_iff, Flag.alternate_iff]; omega
theorem copy_KK' {q r p' : Fin n} (h2 : p' ≠ q) (h3 : p' ≠ r) : KK (copy D q r) q p' = KK D r p' := by
  refine Su_ext fun i => Su_ext fun j => ?_
  unfold Flag.kr
  show Flag.ch (((if q = q then D.page i r else D.page i q) : Fin 3).val = ((if p' = q then D.page j r else D.page j p') : Fin 3).val) (2 * D.a i) (if q = q then 2 * D.b r + 1 else 2 * D.b q) (2 * D.a j) (if p' = q then 2 * D.b r + 1 else 2 * D.b p') = _
  simp only [↓reduceIte, ite_eq_right h2]
  refine Flag.ch_congr _ ?_
  have := D.ab i r; have := D.ab j r; have := D.ab i p'; have := D.ab j p'; have : D.b p' ≠ D.b r := fun h => h3 (D.b_inj _ _ h)
  rw [Flag.alternate_iff, Flag.alternate_iff]; omega

/-- crossings on the edges at `q` -/
def cv (q : Fin n) : Int := Su fun p => KK D q p
theorem split_KK (q : Fin n) : 2 * (crossings D : Int) = (Su fun p => Su fun p' => ic (p ≠ q ∧ p' ≠ q) * KK D p p') + 2 * cv D q := by
  rw [← sum_KK]
  have h : ∀ p p' : Fin n, KK D p p' = ic (p ≠ q ∧ p' ≠ q) * KK D p p' + (ic (q = p) * KK D q p' + ic (q = p') * KK D q p) := by
    intro p p'
    by_cases h1 : p = q <;> by_cases h2 : p' = q
    · rw [h1, h2, KK_self]; simp only [Int.mul_zero, Int.add_zero]
    · rw [ic_false (p := p ≠ q ∧ p' ≠ q) (fun h => h.1 h1), ic_true h1.symm, ic_false (p := q = p') (fun h => h2 h.symm), h1]; omega
    · rw [ic_false (p := p ≠ q ∧ p' ≠ q) (fun h => h.2 h2), ic_true (p := q = p') h2.symm, ic_false (p := q = p) (fun h => h1 h.symm), h2, KK_symm D p q]; omega
    · rw [ic_true (p := p ≠ q ∧ p' ≠ q) ⟨h1, h2⟩, ic_false (p := q = p) (fun h => h1 h.symm), ic_false (p := q = p') (fun h => h2 h.symm)]; omega
  rw [Su_ext fun p => Su_ext fun p' => h p p']
  simp only [Su_add, Su_smul, Su_smul_right, Su_one]
  show _ + (1 * cv D q + 1 * cv D q) = _
  omega
theorem cv_copy (q r : Fin n) : cv (copy D q r) q ≤ cv D r + (m : Int) * m := by
  have h : ∀ p, KK (copy D q r) q p ≤ KK D r p + ic (r = p) * ((m : Int) * m) := by
    intro p
    have h0 := KK_nonneg D r p
    by_cases h1 : p = q
    · rw [h1, KK_self]; have := KK_nonneg D r q; have := Int.mul_nonneg (ic_nonneg (r = q)) (Int.mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg m)); omega
    · by_cases h2 : p = r
      · rw [ic_true h2.symm, Int.one_mul]; have := KK_le (copy D q r) q p; omega
      · rw [copy_KK' D h1 h2, ic_false (p := r = p) fun h => h2 h.symm]; omega
  have h2 := Su_mono h
  rw [Su_add, Su_smul_right, Su_one, Int.one_mul] at h2
  exact h2
/-- **All vertices have about the same number of crossings.** -/
theorem cv_le (hD : ∀ D' : BookDrawing m n 3, crossings D ≤ crossings D') (q r : Fin n) : cv D q ≤ cv D r + (m : Int) * m := by
  by_cases hr : r = q
  · rw [hr]; have := Int.mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg m); omega
  have h1 := hD (copy D q r)
  have h2 := split_KK D q
  have h3 := split_KK (copy D q r) q
  have h4 := cv_copy D q r
  have h5 : (Su fun p => Su fun p' => ic (p ≠ q ∧ p' ≠ q) * KK (copy D q r) p p') = Su fun p => Su fun p' => ic (p ≠ q ∧ p' ≠ q) * KK D p p' := by
    refine Su_ext fun p => Su_ext fun p' => ?_
    rcases ic_or (p ≠ q ∧ p' ≠ q) with ⟨h, e⟩ | ⟨h, e⟩
    · rw [e, copy_KK D h.1 h.2]
    · rw [e, Int.zero_mul, Int.zero_mul]
  rw [h5] at h3
  omega
theorem cv_bound (hD : ∀ D' : BookDrawing m n 3, crossings D ≤ crossings D') (q : Fin n) : (n : Int) * cv D q ≤ 2 * (crossings D : Int) + n * ((m : Int) * m) := by
  have h := Su_mono fun r => cv_le D hD q r
  rw [Su_const, Su_add, Su_const] at h
  have h2 : (Su fun r => cv D r) = 2 * (crossings D : Int) := sum_KK D
  rw [h2] at h
  grind
end
end BookCrossing.Stable.Star
