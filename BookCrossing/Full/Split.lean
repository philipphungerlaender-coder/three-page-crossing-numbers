import BookCrossing.Full.Edges
/-!
# Corners and pairs of wrong edges
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {n m : Nat}
/-- the number of edges -/
def ct (O : Fin n → Fin m → Bool) : Int := su fun q => su fun p => bi (O q p)
theorem ct_nonneg (O : Fin n → Fin m → Bool) : 0 ≤ ct O := su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _

/-- The wrong edges of one type are divided into corners and two classes with weights. -/
theorem split_class (O S : Fin n → Fin m → Bool) (V : Fin n → Fin m → Int) (A : Fin n → Int) (B : Fin m → Int) (K : Int)
    (h : ∀ q p, O q p = true → (S q p = true ∧ 0 ≤ V q p) ∨ A q - K ≤ V q p ∨ B p - K ≤ V q p) :
    ∃ O0 O1 O2 : Fin n → Fin m → Bool, (∀ q p, bi (O q p) = bi (O0 q p) + bi (O1 q p) + bi (O2 q p)) ∧ (∀ q p, O0 q p = true → S q p = true) ∧
      ((su fun q => su fun p => bi (O1 q p) * A q) - K * ct O1) + ((su fun q => su fun p => bi (O2 q p) * B p) - K * ct O2) ≤ su fun q => su fun p => bi (O q p) * V q p := by
  refine ⟨fun q p => O q p && (S q p && decide (0 ≤ V q p)), fun q p => O q p && (!(S q p && decide (0 ≤ V q p)) && decide (A q - K ≤ V q p)),
    fun q p => O q p && (!(S q p && decide (0 ≤ V q p)) && !decide (A q - K ≤ V q p)), fun q p => ?_, fun q p r => ?_, ?_⟩
  · dsimp only
    cases O q p <;> cases (S q p && decide (0 ≤ V q p)) <;> cases decide (A q - K ≤ V q p) <;> rfl
  · exact (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 r).2).1
  · unfold ct
    rw [← su_smul, ← su_smul, ← su_sub, ← su_sub, ← su_add]
    refine su_le fun q => ?_
    rw [← su_smul, ← su_smul, ← su_sub, ← su_sub, ← su_add]
    refine su_le fun p => ?_
    have k := h q p
    dsimp only
    cases e : O q p
    · simp only [Bool.false_and, bi_false (p := false) rfl]; omega
    · have k := k e
      cases e1 : (S q p && decide (0 ≤ V q p))
      · by_cases g : A q - K ≤ V q p
        · rw [decide_eq_true g]
          simp only [Bool.true_and, Bool.not_false, Bool.not_true, bi_false (p := false) rfl, bi_true (p := true) rfl]; omega
        · rw [decide_eq_false g]
          simp only [Bool.true_and, Bool.not_false, bi_false (p := false) rfl, bi_true (p := true) rfl]
          rcases k with k | k | k
          · rw [k.1, decide_eq_true k.2] at e1; exact Bool.noConfusion e1
          · omega
          · omega
      · have g := of_decide_eq_true (Bool.and_eq_true_iff.1 e1).2
        simp only [Bool.true_and, Bool.not_true, Bool.false_and, bi_false (p := false) rfl, bi_true (p := true) rfl]; omega

/-- only one vertex of a group has the rank 0 -/
theorem one_first {J : Fin n → Nat} {R : Fin n → Fin n → Bool} (o : Ord J R) (c : Nat) : (su fun q => bi (decide (lf R q = 0) && Nat.beq (J q) c)) ≤ 1 := by
  have h1 := o.rank (fun q => decide (lf R q = 0) && Nat.beq (J q) c) c fun q r => beq_iff.1 (Bool.and_eq_true_iff.1 r).2
  have h2 : (su fun q => bi (decide (lf R q = 0) && Nat.beq (J q) c) * (2 * lf R q + 1)) = su fun q => bi (decide (lf R q = 0) && Nat.beq (J q) c) := by
    refine su_congr fun q => ?_
    rw [bi_mul_congr (y := 1) fun r => ?_, Int.mul_one]
    have := of_decide_eq_true (Bool.and_eq_true_iff.1 r).1
    omega
  rw [h2] at h1
  have h0 : 0 ≤ su fun q => bi (decide (lf R q = 0) && Nat.beq (J q) c) := su_nonneg fun _ => bi_nonneg _
  generalize (su fun q => bi (decide (lf R q = 0) && Nat.beq (J q) c)) = s at *
  rcases (by omega : s ≤ 1 ∨ 2 ≤ s) with g | g
  · exact g
  · have := Int.mul_le_mul_of_nonneg_right g h0; omega
theorem one_corner {J : Fin n → Nat} {I : Fin m → Nat} {Rb : Fin n → Fin n → Bool} {Ra : Fin m → Fin m → Bool} (hb : Ord J Rb) (ha : Ord I Ra) (O : Fin n → Fin m → Bool) (c c' : Nat)
    (h : ∀ q p, O q p = true → lf Rb q = 0 ∧ lf Ra p = 0 ∧ J q = c ∧ I p = c') : ct O ≤ 1 := by
  have h1 : ct O ≤ su fun q => su fun p => bi (decide (lf Rb q = 0) && Nat.beq (J q) c) * bi (decide (lf Ra p = 0) && Nat.beq (I p) c') := by
    refine su_le fun q => su_le fun p => ?_
    rw [← bi_and]
    refine bi_le fun r => ?_
    obtain ⟨r1, r2, r3, r4⟩ := h q p r
    rw [decide_eq_true r1, decide_eq_true r2, r3, r4, Nat.beq_refl, Nat.beq_refl]; rfl
  rw [su_mul] at h1
  have := Int.mul_le_mul (one_first hb c) (one_first ha c') (su_nonneg fun _ => bi_nonneg _) (by omega)
  omega

/-- the pairs of edges that need a correction term -/
theorem pairs_bound (Z N : Fin n → Fin m → Int) (X : Fin n → Fin m → Fin n → Fin m → Bool) (h : ∀ v s w t, bi (X v s w t) ≤ Z v s * N w t + N v s * Z w t + N v s * N w t) :
    Q4 (fun v w s t => bi (X v s w t)) ≤ 2 * ((su fun v => su fun s => Z v s) * su fun v => su fun s => N v s) + (su fun v => su fun s => N v s) * su fun v => su fun s => N v s := by
  have prod : ∀ F G : Fin n → Fin m → Int, (su fun v => su fun s => su fun w => su fun t => F v s * G w t) = (su fun v => su fun s => F v s) * su fun v => su fun s => G v s := by
    intro F G
    simp only [su_smul, su_smul']
  rw [q4_mid]
  refine Int.le_trans (su_le fun v => su_le fun s => su_le fun w => su_le fun t => h v s w t) ?_
  simp only [su_add, prod]
  have := Int.mul_comm (su fun v => su fun s => N v s) (su fun v => su fun s => Z v s)
  omega
end
end BookCrossing.Stable
