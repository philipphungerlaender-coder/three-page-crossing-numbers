import BookCrossing.Any.Final
/-!
# Two consequences of the main inequality

* `m` divisible by 3 and `n ≥ 20 m`: no loss at all,
* all `m` and `n`: a loss of at most a constant times `(m + n)³ / (m n)`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {n m : Nat} {J : Fin n → Nat} {I : Fin m → Nat} {Rb : Fin n → Fin n → Bool} {Ra : Fin m → Fin m → Bool}
/-- every wrong edge has at least the weight `b` -/
theorem wt_ge (a b : Nat) (O : Fin n → Fin m → Bool) : b * su (eb O) ≤ wt a b O Rb Ra := by
  unfold wt eb
  rw [← su_smul]
  refine su_le fun q => ?_
  rw [← su_smul]
  refine su_le fun p => ?_
  rw [Int.mul_comm]
  refine bi_mul_le fun _ => ?_
  have h1 := Int.mul_nonneg (by omega : 0 ≤ (a : Int)) (by have := lf_nonneg (R := Rb) q; omega : 0 ≤ lf Rb q + 1)
  have h2 := Int.mul_nonneg (by omega : 0 ≤ (b : Int)) (lf_nonneg (R := Ra) p)
  rw [Int.mul_add (b : Int)]; omega

/-- the number of vertices with a small rank -/
theorem few_small (o : Ord J Rb) (hJ : ∀ w, J w < 3) {a K : Int} (hK : 0 ≤ K) : 9 * a * (su fun q => bi (decide (9 * a * (lf Rb q + 1) < 10 * K))) ≤ 60 * K := by
  have one : ∀ j, 9 * a * (su fun q => bi (decide (9 * a * (lf Rb q + 1) < 10 * K) && Nat.beq (J q) j)) ≤ 20 * K := by
    intro j
    have h1 := o.rank (fun q => decide (9 * a * (lf Rb q + 1) < 10 * K) && Nat.beq (J q) j) j fun q r => beq_iff.1 (Bool.and_eq_true_iff.1 r).2
    have c0 : 0 ≤ su fun q => bi (decide (9 * a * (lf Rb q + 1) < 10 * K) && Nat.beq (J q) j) := su_nonneg fun _ => bi_nonneg _
    by_cases ha : 0 ≤ a
    · have h2 := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ 9 * a)
      have h3 : 9 * a * (su fun q => bi (decide (9 * a * (lf Rb q + 1) < 10 * K) && Nat.beq (J q) j) * (2 * lf Rb q + 1)) ≤ su fun q => bi (decide (9 * a * (lf Rb q + 1) < 10 * K) && Nat.beq (J q) j) * (20 * K) := by
        rw [← su_smul]
        refine su_le fun q => ?_
        rw [Int.mul_left_comm]
        refine bi_mul_le fun r => ?_
        have r1 := of_decide_eq_true (Bool.and_eq_true_iff.1 r).1
        grind
      rw [su_smul'] at h3
      generalize (su fun q => bi (decide (9 * a * (lf Rb q + 1) < 10 * K) && Nat.beq (J q) j)) = c at *
      by_cases hc : c = 0
      · rw [hc]; omega
      · refine Int.le_of_mul_le_mul_left (a := c) ?_ (by omega)
        have := Int.le_trans h2 h3
        grind
    · have := Int.mul_nonneg (by omega : 0 ≤ -(9 * a)) c0
      grind
  have h0 := one 0
  have h1 := one 1
  have h2 := one 2
  have s : (su fun q => bi (decide (9 * a * (lf Rb q + 1) < 10 * K))) = (su fun q => bi (decide (9 * a * (lf Rb q + 1) < 10 * K) && Nat.beq (J q) 0)) +
      (su fun q => bi (decide (9 * a * (lf Rb q + 1) < 10 * K) && Nat.beq (J q) 1)) + su fun q => bi (decide (9 * a * (lf Rb q + 1) < 10 * K) && Nat.beq (J q) 2) := by
    rw [← su_add, ← su_add]
    refine su_congr fun q => ?_
    have := three_groups (hJ q)
    rw [bi_and, bi_and, bi_and, ← Int.mul_add, ← Int.mul_add, this, Int.mul_one]
  rw [s, Int.mul_add, Int.mul_add]; omega

/-- For wrong edges of one type, the loss is larger than the weight only at few vertices. -/
theorem type_error (ob : Ord J Rb) (oa : Ord I Ra) (hJ : ∀ w, J w < 3) (O : Fin n → Fin m → Bool) (ca : Nat → Nat) (hO : ∀ q p, O q p = true → I p = ca (J q)) (a b : Nat) {K : Int} (hK : 0 ≤ K) :
    9 * a * (b * (20 * (K * su (eb O)) - 18 * wt a b O Rb Ra)) ≤ 720 * (K * K * K) := by
  have h1 : (b : Int) * (20 * (K * su (eb O)) - 18 * wt a b O Rb Ra) ≤ su fun q => bi (decide (9 * a * (lf Rb q + 1) < 10 * K)) * (12 * (K * K)) := by
    unfold wt
    rw [← su_smul K, ← su_smul 20, ← su_smul 18, ← su_sub, ← su_smul]
    refine su_le fun q => ?_
    have E0 := eb_nonneg O q
    have l0 := lf_nonneg (R := Rb) q
    have r1 := oa.rank (O q) (ca (J q)) fun p e => hO q p e
    have r2 : (a : Int) * (lf Rb q + 1) * (2 * eb O q) + b * (eb O q * eb O q) ≤ 2 * su fun p => bi (O q p) * (a * (lf Rb q + 1) + b * (lf Ra p + 1)) := by
      have r3 := Int.mul_le_mul_of_nonneg_left r1 (by omega : 0 ≤ (b : Int))
      refine Int.le_trans (Int.add_le_add_left r3 _) ?_
      unfold eb
      rw [← su_smul 2, ← su_smul ((a : Int) * (lf Rb q + 1)), ← su_smul (b : Int), ← su_smul 2, ← su_add]
      refine su_le fun p => ?_
      have := Int.mul_nonneg (bi_nonneg (O q p)) (by omega : 0 ≤ (b : Int))
      grind
    generalize (su fun p => bi (O q p) * (a * (lf Rb q + 1) + b * (lf Ra p + 1))) = w at *
    generalize eb O q = E at *
    have r4 := Int.mul_le_mul_of_nonneg_left r2 (by omega : 0 ≤ (b : Int))
    by_cases s : 9 * (a : Int) * (lf Rb q + 1) < 10 * K
    · rw [bi_true (decide_eq_true s), Int.one_mul]
      have s1 := mul_self_nonneg (9 * (b * E) - 10 * K)
      have s2 := Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ (b : Int)) E0) (Int.mul_nonneg (by omega : 0 ≤ (a : Int)) (by omega : 0 ≤ lf Rb q + 1))
      have s3 := mul_self_nonneg K
      grind
    · rw [bi_false (decide_eq_false s), Int.zero_mul]
      have s1 := Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ (b : Int)) E0) (by omega : 0 ≤ 9 * (a : Int) * (lf Rb q + 1) - 10 * K)
      have s2 := mul_self_nonneg (b * E)
      grind
  rw [su_smul'] at h1
  have h2 := few_small ob hJ (a := a) hK
  have h3 := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ 9 * (a : Int))
  have h4 := Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg (by omega : (0 : Int) ≤ 12) (mul_self_nonneg K))
  grind
end
end BookCrossing.Stable
