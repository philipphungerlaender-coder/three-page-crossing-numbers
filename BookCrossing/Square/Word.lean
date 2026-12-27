import BookCrossing.Surplus.Word
/-!
# The word of two vertices of a group, for arbitrary sizes of the opposite groups

`vq μ τ β` is twice the least cost of a pair of vertices of `A_{c+2}` if the first one has no wrong edge to `B_c`. The word costs more if the second vertex has more than `pos (τ - β)` wrong edges with `f = 2` to the left neighbour.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- a part of a group whose pairs cost little is small -/
theorem few_pairs {u b P T : Int} (hb : 1000 ≤ b) (e : u * u = u + 2 * P) (h1 : 4 * P ≤ T) (h2 : 100 * T ≤ b * b) : 10 * u ≤ b := by
  rcases (by omega : 10 * u ≤ b ∨ b + 1 ≤ 10 * u) with g | g
  · exact g
  · exfalso
    have p := Int.mul_le_mul g (by omega : b - 9 ≤ 10 * u - 10) (by omega) (by omega)
    have q := Int.mul_le_mul_of_nonneg_right hb (by omega : 0 ≤ b)
    grind
/-- the product of an integer and the number before it is not negative -/
theorem mul_pred_nonneg (x : Int) : 0 ≤ x * (x - 1) := by
  have := mul_succ_nonneg (x - 1)
  rw [Int.sub_add_cancel, Int.mul_comm] at this; exact this
/-- twice the least cost of a pair -/
def vq (μ τ β : Int) : Int := if τ ≤ β ∧ μ ≤ β then β * (β - 1) + μ * (μ - 1) + τ * (τ - 1) else if τ ≤ β then τ * (τ - 1) else if μ ≤ β then μ * (μ - 1) else 0
theorem vq_nonneg (μ τ β : Int) : 0 ≤ vq μ τ β := by
  have h1 := mul_pred_nonneg β
  have h2 := mul_pred_nonneg μ
  have h3 := mul_pred_nonneg τ
  unfold vq
  split
  · omega
  · split
    · exact h3
    · split <;> omega
theorem vq_symm (μ τ β : Int) : vq μ τ β = vq τ μ β := by
  unfold vq
  by_cases g : τ ≤ β <;> by_cases g' : μ ≤ β
  · rw [ite_eq_left ⟨g, g'⟩, ite_eq_left ⟨g', g⟩]; omega
  · rw [ite_eq_right (fun e => g' e.2), ite_eq_left g, ite_eq_right (fun e => g' e.1), ite_eq_right g', ite_eq_left g]
  · rw [ite_eq_right (fun e => g e.1), ite_eq_right g, ite_eq_left g', ite_eq_right (fun e => g e.2), ite_eq_left g']
  · rw [ite_eq_right (fun e => g e.1), ite_eq_right g, ite_eq_right g', ite_eq_right (fun e => g e.2), ite_eq_right g', ite_eq_right g]

/-- three forms of the word -/
theorem word_forms (μ τ β y y' : Int) :
    wt3 (-β - (y' + y) + 0) (-μ - (0 + 0) + y') (-τ + 0 + y) = 2 * (β * (β - 1) + μ * (μ - 1) + τ * (τ - 1)) + 4 * (y * (y + β - τ) + y * y') + 4 * (y' * y' + (β - μ) * y') ∧
    wt3 (-β - (y' + y) + 0) (-μ - (0 + 0) + y') (-τ + 0 + y) = 2 * ((β + y') * (β + y' - 1) + (μ - y') * (μ - y' - 1) + τ * (τ - 1)) + 4 * (y * (y + β - τ) + y * y') ∧
    wt3 (-β - (y' + y) + 0) (-μ - (0 + 0) + y') (-τ + 0 + y) = 2 * ((β + y) * (β + y - 1) + (τ - y) * (τ - y - 1) + μ * (μ - 1)) + 4 * (y * y') + 4 * (y' * y' + (β - μ) * y') := by
  unfold wt3
  refine ⟨?_, ?_, ?_⟩ <;> grind
/-- **The least cost of the word** -/
theorem word_ge {μ τ β y y' : Int} (hy : 0 ≤ y) (hy' : 0 ≤ y') : 2 * vq μ τ β ≤ wt3 (-β - (y' + y) + 0) (-μ - (0 + 0) + y') (-τ + 0 + y) := by
  obtain ⟨e1, e2, e3⟩ := word_forms μ τ β y y'
  have p := Int.mul_nonneg hy hy'
  have p' := mul_self_nonneg y'
  have n0 : 0 ≤ wt3 (-β - (y' + y) + 0) (-μ - (0 + 0) + y') (-τ + 0 + y) := by
    have h1 := mul_succ_nonneg (-β - (y' + y) + 0)
    have h2 := mul_succ_nonneg (-μ - (0 + 0) + y')
    have h3 := mul_succ_nonneg (-τ + 0 + y)
    unfold wt3; omega
  unfold vq
  by_cases g : τ ≤ β <;> by_cases g' : μ ≤ β
  · rw [ite_eq_left ⟨g, g'⟩]
    have q1 := Int.mul_nonneg hy (by omega : 0 ≤ y + β - τ)
    have q2 := Int.mul_nonneg (by omega : 0 ≤ β - μ) hy'
    omega
  · rw [ite_eq_right (fun e => g' e.2), ite_eq_left g]
    have q1 := Int.mul_nonneg hy (by omega : 0 ≤ y + β - τ)
    have q2 := mul_pred_nonneg (β + y')
    have q3 := mul_pred_nonneg (μ - y')
    omega
  · rw [ite_eq_right (fun e => g e.1), ite_eq_right g, ite_eq_left g']
    have q1 := Int.mul_nonneg (by omega : 0 ≤ β - μ) hy'
    have q2 := mul_pred_nonneg (β + y)
    have q3 := mul_pred_nonneg (τ - y)
    omega
  · rw [ite_eq_right (fun e => g e.1), ite_eq_right g, ite_eq_right g']; omega
/-- another lower bound, for more than `pos (τ - β)` wrong edges -/
theorem word_gt {μ τ β y y' : Int} (hy' : 0 ≤ y') :
    2 * vq μ τ β + 4 * (y * (y + β - τ) + y * y') ≤ wt3 (-β - (y' + y) + 0) (-μ - (0 + 0) + y') (-τ + 0 + y) := by
  obtain ⟨e1, e2, e3⟩ := word_forms μ τ β y y'
  have p' := mul_self_nonneg y'
  have h1 := mul_pred_nonneg β
  have h2 := mul_pred_nonneg μ
  have h3 := mul_pred_nonneg τ
  have h4 := mul_pred_nonneg (β + y')
  have h5 := mul_pred_nonneg (μ - y')
  unfold vq
  by_cases g : τ ≤ β <;> by_cases g' : μ ≤ β
  · rw [ite_eq_left ⟨g, g'⟩]
    have q2 := Int.mul_nonneg (by omega : 0 ≤ β - μ) hy'
    omega
  · rw [ite_eq_right (fun e => g' e.2), ite_eq_left g]; omega
  · rw [ite_eq_right (fun e => g e.1), ite_eq_right g, ite_eq_left g']
    have q1 := Int.mul_nonneg (by omega : 0 ≤ β - μ) hy'
    omega
  · rw [ite_eq_right (fun e => g e.1), ite_eq_right g, ite_eq_right g']; omega

/-- two vertices with cells; `r`, `z` are the numbers of the cells of one kind, `u` is the number of the other cells of the second vertex, and `Z` is the cost of the pairs of vertices of `B_{c+2}` -/
theorem pair_num {μ τ β θ y y' z z' r u Z : Int} (hθ : θ = 0 ∨ (θ = 1 ∧ τ < β)) (hz : 0 ≤ z) (hz' : 0 ≤ z') (hu : 0 ≤ u) (hy : z + u ≤ y) (hy' : z' ≤ y') (hZ : 0 ≤ Z) (k : 2 * (r * z) ≤ Z + z * z + z + z * z') :
    2 * vq μ τ β + 4 * ((1 + θ) * (pos (r - pos (τ - β)) * pos (z - pos (τ - β)))) + 4 * (pos (z + u - pos (τ - β)) - pos (z - pos (τ - β))) ≤ wt3 (-β - (y' + y) + 0) (-μ - (0 + 0) + y') (-τ + 0 + y) + 4 * Z := by
  have w0 := word_ge (μ := μ) (τ := τ) (β := β) (by omega : 0 ≤ y) (by omega : 0 ≤ y')
  have w := word_gt (μ := μ) (τ := τ) (β := β) (y := y) (by omega : 0 ≤ y')
  obtain ⟨i, hi⟩ : ∃ i, i = pos (τ - β) := ⟨_, rfl⟩
  have i0 : 0 ≤ i ∧ τ - β ≤ i ∧ (τ < β → i = 0) := by rw [hi]; unfold pos; omega
  rw [← hi]
  rcases pos_cases (z + u - i) with ⟨g5, g6⟩ | ⟨g5, g6⟩
  · have g3 : pos (z - i) = 0 := by unfold pos; omega
    rw [g5, g3, Int.mul_zero, Int.mul_zero]; omega
  -- the word in terms of `t = z + u`
  obtain ⟨t, ht⟩ : ∃ t, t = z + u := ⟨_, rfl⟩
  rw [← ht] at g5 g6 hy ⊢
  have m0 : 0 ≤ t - i := by omega
  have m1 := Int.mul_le_mul hy (by omega : t - i ≤ y + β - τ) m0 (by omega)
  have m2 := Int.mul_le_mul (by omega : z ≤ y) hy' hz' (by omega)
  have m3 := Int.mul_nonneg hz hz'
  have m4 := Int.mul_le_mul_of_nonneg_left g6 (by omega : 0 ≤ t - 1)
  have e4 : (t - 1) * (t - i) = t * (t - i) - (t - i) := by grind
  rw [e4] at m4
  rw [g5]
  rcases pos_cases (z - i) with ⟨g3, g4⟩ | ⟨g3, g4⟩
  · rw [g3, Int.mul_zero, Int.mul_zero]; omega
  rcases pos_cases (r - i) with ⟨g1, g2⟩ | ⟨g1, g2⟩
  · rw [g1, g3, Int.zero_mul, Int.mul_zero]; omega
  rw [g1, g3]
  have uu := mul_pred_nonneg u
  have uz := Int.mul_nonneg hu hz
  have ui := Int.mul_nonneg hu (by omega : 0 ≤ z - i)
  have e5 : t * (t - i) = z * z - i * z + 2 * (u * z) + u * u - i * u := by rw [ht]; grind
  rcases hθ with rfl | ⟨rfl, g⟩
  · have m5 := Int.mul_nonneg i0.1 (by omega : 0 ≤ r - i)
    have m6 := Int.mul_nonneg hz (by omega : 0 ≤ r - 1)
    grind
  · have i1 := i0.2.2 g
    subst i1
    have n1 := Int.mul_le_mul hy (by omega : t + 1 ≤ y + β - τ) (by omega) (by omega)
    grind
/-- the first vertex has no wrong edge, and the second one has `z` cells of one kind and `u` other ones -/
theorem head_num {μ τ β θ ω y y' z u : Int} (hθ : (θ = 0 ∧ ω = 1) ∨ (θ = 1 ∧ ω = 2 * (β - τ) ∧ τ < β)) (hz : 0 ≤ z) (hu : 0 ≤ u) (hy : z + u ≤ y) (hy' : 0 ≤ y') :
    2 * vq μ τ β + 2 * ((1 + θ) * (pos (z - pos (τ - β)) * pos (z - pos (τ - β))) + ω * pos (z - pos (τ - β))) + 4 * (pos (z + u - pos (τ - β)) - pos (z - pos (τ - β))) ≤ wt3 (-β - (y' + y) + 0) (-μ - (0 + 0) + y') (-τ + 0 + y) := by
  have w0 := word_ge (μ := μ) (τ := τ) (β := β) (by omega : 0 ≤ y) (by omega : 0 ≤ y')
  have w := word_gt (μ := μ) (τ := τ) (β := β) (y := y) (by omega : 0 ≤ y')
  obtain ⟨i, hi⟩ : ∃ i, i = pos (τ - β) := ⟨_, rfl⟩
  have i0 : 0 ≤ i ∧ τ - β ≤ i ∧ (τ < β → i = 0) := by rw [hi]; unfold pos; omega
  rw [← hi]
  rcases pos_cases (z + u - i) with ⟨g5, g6⟩ | ⟨g5, g6⟩
  · have g3 : pos (z - i) = 0 := by unfold pos; omega
    rw [g5, g3, Int.mul_zero, Int.mul_zero, Int.mul_zero]; omega
  obtain ⟨t, ht⟩ : ∃ t, t = z + u := ⟨_, rfl⟩
  rw [← ht] at g5 g6 hy ⊢
  have m2 := Int.mul_nonneg (by omega : 0 ≤ y) hy'
  rw [g5]
  rcases hθ with ⟨rfl, rfl⟩ | ⟨rfl, rfl, g⟩
  · have m1 := Int.mul_le_mul hy (by omega : t - i ≤ y + β - τ) (by omega) (by omega)
    have m3 := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ t) (by omega : 0 ≤ t - i)
    rcases pos_cases (z - i) with ⟨g3, g4⟩ | ⟨g3, g4⟩
    · rw [g3, Int.mul_zero, Int.mul_zero, Int.mul_zero]; omega
    · rw [g3]
      have k1 := Int.mul_nonneg (by omega : 0 ≤ z - i - 1) (by omega : 0 ≤ z - i)
      have k2 := Int.mul_nonneg i0.1 (by omega : 0 ≤ t - i)
      have k3 := Int.mul_nonneg hu (by omega : 0 ≤ z - i - 1)
      have k4 := Int.mul_nonneg hu hu
      have e1 : t * (t - i) = (z - i) * (z - i) + 2 * (u * (z - i - 1)) + 2 * u + u * u + i * (t - i) := by rw [ht]; grind
      grind
  · have i1 := i0.2.2 g
    subst i1
    have m1 := Int.mul_le_mul hy (by omega : t + (β - τ) ≤ y + β - τ) (by omega) (by omega)
    have uu := mul_pred_nonneg u
    have uz := Int.mul_nonneg hu hz
    have ug := Int.mul_nonneg hu (by omega : 0 ≤ β - τ)
    have e0 : pos (z - 0) = z := by unfold pos; omega
    rw [e0]
    have e1 : t * (t + (β - τ)) = z * z + 2 * (u * z) + u * u + z * (β - τ) + u * (β - τ) := by rw [ht]; grind
    grind
/-- many vertices without wrong edges before a vertex with `y` cells -/
theorem late_num {μ τ β y y' : Int} (hy : 0 ≤ y) (hy' : 0 ≤ y') : 2 * vq μ τ β + 4 * pos (y - pos (τ - β)) ≤ wt3 (-β - (y' + y) + 0) (-μ - (0 + 0) + y') (-τ + 0 + y) := by
  rcases pos_cases (y - pos (τ - β)) with ⟨g3, g4⟩ | ⟨g3, g4⟩
  · rw [g3]; have := word_ge (μ := μ) (τ := τ) (β := β) hy hy'; omega
  · have w := word_gt (μ := μ) (τ := τ) (β := β) (y := y) hy'
    rw [g3]
    have i0 : 0 ≤ pos (τ - β) ∧ τ - β ≤ pos (τ - β) := by unfold pos; omega
    have m1 := Int.mul_nonneg hy hy'
    have m2 := Int.mul_le_mul (by omega : 1 ≤ y) (by omega : y - pos (τ - β) ≤ y + β - τ) (by omega) hy
    omega
/-- the same with the factor 2, if the two groups have different sizes; otherwise one crossing is missing -/
theorem late_two {μ τ β y y' : Int} (hy : 0 ≤ y) (hy' : 0 ≤ y') : 2 * vq μ τ β + 8 * pos (y - pos (τ - β)) ≤ wt3 (-β - (y' + y) + 0) (-μ - (0 + 0) + y') (-τ + 0 + y) + 4 * bi (decide (τ = β)) := by
  rcases pos_cases (y - pos (τ - β)) with ⟨g3, g4⟩ | ⟨g3, g4⟩
  · rw [g3]; have := word_ge (μ := μ) (τ := τ) (β := β) hy hy'; have := bi_nonneg (decide (τ = β)); omega
  · have w := word_gt (μ := μ) (τ := τ) (β := β) (y := y) hy'
    rw [g3]
    have m1 := Int.mul_nonneg hy hy'
    by_cases g : τ = β
    · subst g
      have i0 : pos (τ - τ) = 0 := by unfold pos; omega
      rw [decide_eq_true rfl, bi_true (p := true) rfl, i0]
      have m2 := mul_self_nonneg (y - 1)
      grind
    · have i0 : 0 ≤ pos (τ - β) ∧ τ - β ≤ pos (τ - β) ∧ (τ < β ∨ 1 ≤ pos (τ - β)) := by unfold pos; omega
      rw [decide_eq_false g, bi_false (p := false) rfl]
      rcases i0.2.2 with f | f
      · have m2 := Int.mul_le_mul (by omega : 2 ≤ y + β - τ) (Int.le_refl y) hy (by omega)
        rw [Int.mul_comm (y + β - τ)] at m2
        omega
      · have m2 := Int.mul_le_mul (by omega : 2 ≤ y) (by omega : y - pos (τ - β) ≤ y + β - τ) (by omega) hy
        omega
end BookCrossing.Stable
