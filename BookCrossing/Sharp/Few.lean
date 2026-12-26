import BookCrossing.Sharp.Coarse2
/-!
# Few wrong edges between opposite groups

If there are at most `C` wrong edges between opposite groups, wrong edges to a neighbouring group save only a bounded number of crossings,
because a vertex with such an edge costs something in the words with all vertices before it.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {n m : Nat}
theorem few_before {J : Fin n → Nat} {R : Fin n → Fin n → Bool} (o : Ord J R) (hJ : ∀ w, J w < 3) {C : Int} (hC : 0 ≤ C) : (su fun q => bi (decide (lf R q ≤ C))) ≤ 3 * (2 * C + 1) := by
  have one : ∀ c, (su fun q => bi (decide (lf R q ≤ C) && Nat.beq (J q) c)) ≤ 2 * C + 1 := by
    intro c
    have h1 := o.rank (fun q => decide (lf R q ≤ C) && Nat.beq (J q) c) c fun q r => beq_iff.1 (Bool.and_eq_true_iff.1 r).2
    have h2 : (su fun q => bi (decide (lf R q ≤ C) && Nat.beq (J q) c) * (2 * lf R q + 1)) ≤ su fun q => bi (decide (lf R q ≤ C) && Nat.beq (J q) c) * (2 * C + 1) := by
      refine su_le fun q => bi_mul_le fun r => ?_
      have := of_decide_eq_true (Bool.and_eq_true_iff.1 r).1
      omega
    rw [su_smul'] at h2
    have h0 : 0 ≤ su fun q => bi (decide (lf R q ≤ C) && Nat.beq (J q) c) := su_nonneg fun _ => bi_nonneg _
    generalize (su fun q => bi (decide (lf R q ≤ C) && Nat.beq (J q) c)) = s at *
    rcases (by omega : s ≤ 2 * C + 1 ∨ 2 * C + 1 + 1 ≤ s) with g | g
    · exact g
    · have k := Int.le_trans h1 h2
      have := Int.mul_le_mul_of_nonneg_left g h0
      grind
  have h0 := one 0
  have h1 := one 1
  have h2 := one 2
  have e : (su fun q => bi (decide (lf R q ≤ C))) = (su fun q => bi (decide (lf R q ≤ C) && Nat.beq (J q) 0)) + (su fun q => bi (decide (lf R q ≤ C) && Nat.beq (J q) 1)) + su fun q => bi (decide (lf R q ≤ C) && Nat.beq (J q) 2) := by
    rw [← su_add, ← su_add]
    refine su_congr fun q => ?_
    have := three_groups (hJ q)
    rw [bi_and, bi_and, bi_and, ← Int.mul_add, ← Int.mul_add, this, Int.mul_one]
  omega

/-- `Y w` edges to a neighbouring group at `w` save at most `E v` crossings each for every `v` before `w`, but cost something for all `v` before `w`. -/
theorem one_side {J : Fin n → Nat} {R : Fin n → Fin n → Bool} (o : Ord J R) (hJ : ∀ w, J w < 3) (E Y : Fin n → Int) (hE : ∀ v, 0 ≤ E v) (hY : ∀ v, 0 ≤ Y v) {C : Int} (hC : su E ≤ C) :
    (su fun w => su fun v => bi (R v w) * (4 * (E v * Y w) - 2 * (Y w * (Y w + 1)))) ≤ 6 * ((2 * C + 1) * (C * C)) := by
  have C0 : 0 ≤ C := Int.le_trans (su_nonneg hE) hC
  have k : ∀ w, (su fun v => bi (R v w) * (4 * (E v * Y w) - 2 * (Y w * (Y w + 1)))) ≤ bi (decide (lf R w ≤ C)) * (2 * (C * C)) := by
    intro w
    have e : (su fun v => bi (R v w) * (4 * (E v * Y w) - 2 * (Y w * (Y w + 1)))) = 4 * (Y w * su fun v => bi (R v w) * E v) - 2 * (Y w * (Y w + 1) * lf R w) := by
      unfold lf
      rw [← su_smul, ← su_smul, ← su_smul, ← su_smul, ← su_sub]
      exact su_congr fun v => by grind
    rw [e]
    have a1 : (su fun v => bi (R v w) * E v) ≤ C := Int.le_trans (su_le fun v => by have := Int.mul_le_mul_of_nonneg_right (bi_01 (R v w)).2 (hE v); omega) hC
    have a2 : (su fun v => bi (R v w) * E v) ≤ C * lf R w := by
      unfold lf
      rw [← su_smul]
      refine su_le fun v => ?_
      rw [Int.mul_comm C]
      exact bi_mul_le fun _ => Int.le_trans (su_ge hE v) hC
    have l0 := lf_nonneg (R := R) w
    have y0 := hY w
    generalize (su fun v => bi (R v w) * E v) = S at *
    generalize lf R w = l at *
    generalize Y w = y at *
    by_cases g : l ≤ C
    · rw [bi_true (decide_eq_true g), Int.one_mul]
      have b1 := Int.mul_le_mul_of_nonneg_left a1 y0
      have b2 := Int.mul_le_mul_of_nonneg_left a2 y0
      rcases (by omega : l = 0 ∨ 1 ≤ l) with r | r
      · rw [r, Int.mul_zero, Int.mul_zero] at b2
        rw [r, Int.mul_zero]
        have := mul_self_nonneg C; omega
      · have b3 := Int.mul_le_mul_of_nonneg_left r (Int.mul_nonneg y0 (by omega : 0 ≤ y + 1))
        have b4 := mul_self_nonneg (y - C)
        grind
    · rw [bi_false (decide_eq_false g), Int.zero_mul]
      rcases (by omega : y = 0 ∨ 1 ≤ y) with r | r
      · rw [r]; omega
      · have b1 := Int.mul_le_mul_of_nonneg_left a1 y0
        have b2 := Int.mul_le_mul_of_nonneg_left (by omega : C ≤ l) y0
        have b3 := Int.mul_nonneg (Int.mul_nonneg y0 (by omega : 0 ≤ y - 1)) l0
        grind
  refine Int.le_trans (su_le k) ?_
  rw [su_smul']
  have h1 := Int.mul_le_mul_of_nonneg_right (few_before o hJ C0) (by have := mul_self_nonneg C; omega : 0 ≤ 2 * (C * C))
  grind

/-- the loss at a pair, up to terms that are paid by all pairs -/
theorem pair_few (x y t E F : Int) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) (hE : 0 ≤ E) (hF : 0 ≤ F) :
    4 * (E * y) + 4 * (F * x) - 4 * (E * t) - 4 * (F * t) - 2 * ((-t + x + y) * (-t + x + y + 1)) ≤
      (4 * (E * pos (y - t)) - 2 * (pos (y - t) * (pos (y - t) + 1))) + (4 * (F * pos (x - t)) - 2 * (pos (x - t) * (pos (x - t) + 1))) := by
  have a1 := Int.mul_le_mul_of_nonneg_left (le_pos (y - t)) hE
  have a2 := Int.mul_le_mul_of_nonneg_left (le_pos (x - t)) hF
  have p0 := pos_nonneg (y - t)
  have p1 := pos_nonneg (x - t)
  have key : 2 * (pos (y - t) * (pos (y - t) + 1)) + 2 * (pos (x - t) * (pos (x - t) + 1)) ≤ 2 * ((-t + x + y) * (-t + x + y + 1)) := by
    rcases (by omega : (pos (y - t) = 0 ∧ pos (x - t) = 0) ∨ (0 < pos (y - t) ∨ 0 < pos (x - t))) with g | g
    · rw [g.1, g.2]
      have := mul_succ_nonneg (-t + x + y); omega
    · have h : pos (y - t) + pos (x - t) ≤ -t + x + y := by
        have q1 : pos (y - t) = 0 ∨ pos (y - t) = y - t := by unfold pos; split <;> omega
        have q2 : pos (x - t) = 0 ∨ pos (x - t) = x - t := by unfold pos; split <;> omega
        omega
      have h1 := Int.mul_le_mul h (by omega : pos (y - t) + pos (x - t) + 1 ≤ -t + x + y + 1) (by omega) (by omega)
      have h2 := Int.mul_nonneg p0 p1
      grind
  have r1 : E * (y - t) = E * y - E * t := Int.mul_sub _ _ _
  have r2 : F * (x - t) = F * x - F * t := Int.mul_sub _ _ _
  omega

/-- **The pairs of vertices of one group, if there are few wrong edges.** Here `t` is the number of vertices that are missing in the opposite group. -/
theorem pair_sum_few {J : Fin n → Nat} {R : Fin n → Fin n → Bool} (o : Ord J R) (hJ : ∀ w, J w < 3) (t x y E F : Fin n → Int) (ht : ∀ v w, R v w = true → t v = t w) (ht0 : ∀ v, 0 ≤ t v)
    (hx : ∀ v, 0 ≤ x v) (hy : ∀ v, 0 ≤ y v) (hE : ∀ v, 0 ≤ E v) (hF : ∀ v, 0 ≤ F v) {C : Int} (cE : su E ≤ C) (cF : su F ≤ C) :
    4 * (su fun v => E v * su fun w => bi (R v w) * y w) + 4 * (su fun w => F w * su fun v => bi (R v w) * x v) ≤
      (su fun v => su fun w => bi (R v w) * (2 * ((-t v + x v + y w) * (-t v + x v + y w + 1)))) + 4 * (su fun v => rg R v * (E v * t v)) + 4 * (su fun w => lf R w * (F w * t w)) + 12 * ((2 * C + 1) * (C * C)) := by
  have s1 := one_side o hJ E (fun w => pos (y w - t w)) hE (fun _ => pos_nonneg _) cE
  have s2 := one_side o.rev hJ F (fun v => pos (x v - t v)) hF (fun _ => pos_nonneg _) cF
  rw [su_comm] at s1
  have e1 : (su fun v => rg R v * (E v * t v)) = su fun v => su fun w => bi (R v w) * (E v * t v) := su_congr fun v => (su_smul' _ _).symm
  have e2 : (su fun w => lf R w * (F w * t w)) = su fun v => su fun w => bi (R v w) * (F w * t w) := by
    rw [su_comm fun v w => bi (R v w) * (F w * t w)]; exact su_congr fun v => (su_smul' _ _).symm
  have e3 : (su fun v => E v * su fun w => bi (R v w) * y w) = su fun v => su fun w => bi (R v w) * (E v * y w) :=
    su_congr fun v => by rw [← su_smul]; exact su_congr fun w => Int.mul_left_comm _ _ _
  have e4 : (su fun w => F w * su fun v => bi (R v w) * x v) = su fun v => su fun w => bi (R v w) * (F w * x v) := by
    rw [su_comm fun v w => bi (R v w) * (F w * x v)]
    exact su_congr fun v => by rw [← su_smul]; exact su_congr fun w => Int.mul_left_comm _ _ _
  have k : 4 * (su fun v => su fun w => bi (R v w) * (E v * y w)) + 4 * (su fun v => su fun w => bi (R v w) * (F w * x v)) - 4 * (su fun v => su fun w => bi (R v w) * (E v * t v)) - 4 * (su fun v => su fun w => bi (R v w) * (F w * t w)) -
      (su fun v => su fun w => bi (R v w) * (2 * ((-t v + x v + y w) * (-t v + x v + y w + 1)))) ≤
      (su fun v => su fun w => bi (R v w) * (4 * (E v * pos (y w - t w)) - 2 * (pos (y w - t w) * (pos (y w - t w) + 1)))) +
      su fun v => su fun w => bi (R v w) * (4 * (F w * pos (x v - t v)) - 2 * (pos (x v - t v) * (pos (x v - t v) + 1))) := by
    rw [← su_smul, ← su_smul, ← su_smul, ← su_smul, ← su_add, ← su_sub, ← su_sub, ← su_sub, ← su_add]
    refine su_le fun v => ?_
    rw [← su_smul, ← su_smul, ← su_smul, ← su_smul, ← su_add, ← su_sub, ← su_sub, ← su_sub, ← su_add]
    refine su_le fun w => ?_
    have h : bi (R v w) * (4 * (E v * y w) + 4 * (F w * x v) - 4 * (E v * t v) - 4 * (F w * t w) - 2 * ((-t v + x v + y w) * (-t v + x v + y w + 1))) ≤
        bi (R v w) * ((4 * (E v * pos (y w - t w)) - 2 * (pos (y w - t w) * (pos (y w - t w) + 1))) + (4 * (F w * pos (x v - t v)) - 2 * (pos (x v - t v) * (pos (x v - t v) + 1)))) := bi_mul_le fun r => by
      have := pair_few (x v) (y w) (t w) (E v) (F w) (ht0 w) (hx v) (hy w) (hE v) (hF w)
      rw [ht v w r]; exact this
    grind
  rw [e1, e2, e3, e4]
  omega
end
end BookCrossing.Stable
