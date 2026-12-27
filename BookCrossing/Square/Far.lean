import BookCrossing.Square.Sharp
import BookCrossing.Ratio.Wider
/-!
# All sizes of the groups of the second part, for `n` up to `7 m² / 8`

The best sizes are those of the formula `Ratio.wide` with `i ≤ 2` (`Best`). `sizes_far` compares all other sizes with one of these, with a margin that is a fixed multiple of `a²`; `Tgt` gives the numbers `G` and `Q` of the best sizes.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

/-- the number `G` of edges that a vertex of the first part saves, and the number `Q` of additional pairs, for the best sizes -/
def Tgt (d G Q : Int) : Prop := (d = 0 ∧ ((G = 0 ∧ Q = 0) ∨ (G = 3 ∧ Q = 1) ∨ (G = 6 ∧ Q = 3))) ∨ (d = 1 ∧ ((G = 2 ∧ Q = 0) ∨ (G = 5 ∧ Q = 2) ∨ (G = 8 ∧ Q = 5))) ∨ (d = 2 ∧ ((G = 1 ∧ Q = 0) ∨ (G = 4 ∧ Q = 1) ∨ (G = 7 ∧ Q = 4)))
/-- the best sizes -/
def Best (d μ τ β : Int) : Prop :=
  (d = 0 ∧ ((μ = 0 ∧ τ = 0 ∧ β = 0) ∨ (μ = 0 ∧ τ = -1 ∧ β = 1) ∨ (μ = -1 ∧ τ = 0 ∧ β = 1) ∨ (μ = -1 ∧ τ = -1 ∧ β = 2))) ∨
  (d = 1 ∧ ((μ = 0 ∧ τ = 0 ∧ β = 1) ∨ (μ = 0 ∧ τ = -1 ∧ β = 2) ∨ (μ = -1 ∧ τ = 0 ∧ β = 2) ∨ (μ = -1 ∧ τ = -1 ∧ β = 3))) ∨
  (d = 2 ∧ ((μ = 0 ∧ τ = 1 ∧ β = 1) ∨ (μ = 1 ∧ τ = 0 ∧ β = 1) ∨ (μ = 0 ∧ τ = 0 ∧ β = 2) ∨ (μ = 0 ∧ τ = -1 ∧ β = 3) ∨ (μ = -1 ∧ τ = 0 ∧ β = 3)))
/-- 1 if one of the two corners has groups without a difference -/
def flat (μ τ β : Int) : Int := if τ < β ∧ μ < β then 0 else 1
/-- the margin at the two ends of the range of `b / a²` -/
def Mar (N g G Q H : Int) : Prop := 900 + N + g ≤ 1000 * (4 * (G - g) + (4 * N - 16 * Q)) - 1340 * H ∧ 900 + N + g ≤ 1000 * (21 * (G - g) + (4 * N - 16 * Q)) - 7035 * H

/-! The smallest group is much smaller than the others. -/
theorem big_0 {μ τ β : Int} (hd : μ + τ + β = 0) (g : τ ≤ β) (g' : μ ≤ β) (f : 3 ≤ β) : Mar (2 * vq μ τ β + bm β) (pos (β - τ) + pos (β - μ)) 6 3 (flat μ τ β) := by
  have b0 := bm_nonneg β
  have t1 := tangent μ
  have t2 := tangent τ
  have n1 := tangent β 3
  have n2 := t1 (-2)
  have n3 := t2 (-2)
  have n4 := t1 3
  have n5 := t2 3
  have n6 := t1 (-6)
  have n7 := t2 (-6)
  have p1 : pos (β - τ) = β - τ := by unfold pos; omega
  have p2 : pos (β - μ) = β - μ := by unfold pos; omega
  unfold vq flat Mar
  rw [ite_eq_left ⟨g, g'⟩, p1, p2]
  generalize μ * (μ - 1) = x at *
  generalize τ * (τ - 1) = y at *
  generalize β * (β - 1) = z at *
  rcases (by omega : τ = β ∨ μ = β ∨ (τ < β ∧ μ < β)) with e | e | e
  · rw [ite_eq_right (by omega)]; omega
  · rw [ite_eq_right (by omega)]; omega
  · rw [ite_eq_left e]; omega
theorem big_1 {μ τ β : Int} (hd : μ + τ + β = 1) (g : τ ≤ β) (g' : μ ≤ β) (f : 4 ≤ β) : Mar (2 * vq μ τ β + bm β) (pos (β - τ) + pos (β - μ)) 8 5 (flat μ τ β) := by
  have b0 := bm_nonneg β
  have t1 := tangent μ
  have t2 := tangent τ
  have n1 := tangent β 4
  have n2 := t1 (-2)
  have n3 := t2 (-2)
  have n4 := t1 4
  have n5 := t2 4
  have n6 := t1 (-6)
  have n7 := t2 (-6)
  have p1 : pos (β - τ) = β - τ := by unfold pos; omega
  have p2 : pos (β - μ) = β - μ := by unfold pos; omega
  unfold vq flat Mar
  rw [ite_eq_left ⟨g, g'⟩, p1, p2]
  generalize μ * (μ - 1) = x at *
  generalize τ * (τ - 1) = y at *
  generalize β * (β - 1) = z at *
  rcases (by omega : τ = β ∨ μ = β ∨ (τ < β ∧ μ < β)) with e | e | e
  · rw [ite_eq_right (by omega)]; omega
  · rw [ite_eq_right (by omega)]; omega
  · rw [ite_eq_left e]; omega
theorem big_2 {μ τ β : Int} (hd : μ + τ + β = 2) (g : τ ≤ β) (g' : μ ≤ β) (f : 4 ≤ β) : Mar (2 * vq μ τ β + bm β) (pos (β - τ) + pos (β - μ)) 7 4 (flat μ τ β) := by
  have b0 := bm_nonneg β
  have t1 := tangent μ
  have t2 := tangent τ
  have n1 := tangent β 4
  have n2 := t1 (-2)
  have n3 := t2 (-2)
  have n4 := t1 4
  have n5 := t2 4
  have n6 := t1 (-6)
  have n7 := t2 (-6)
  have p1 : pos (β - τ) = β - τ := by unfold pos; omega
  have p2 : pos (β - μ) = β - μ := by unfold pos; omega
  unfold vq flat Mar
  rw [ite_eq_left ⟨g, g'⟩, p1, p2]
  generalize μ * (μ - 1) = x at *
  generalize τ * (τ - 1) = y at *
  generalize β * (β - 1) = z at *
  rcases (by omega : τ = β ∨ μ = β ∨ (τ < β ∧ μ < β)) with e | e | e
  · rw [ite_eq_right (by omega)]; omega
  · rw [ite_eq_right (by omega)]; omega
  · rw [ite_eq_left e]; omega
/-! The smallest group has almost the best size. -/
instance (N g G Q H : Int) : Decidable (Mar N g G Q H) := by unfold Mar; infer_instance
theorem small_00 {μ τ : Int} (hd : μ + τ + 0 = 0) (g : τ ≤ 0) (g' : μ ≤ 0) : Best 0 μ τ 0 ∨ Mar (2 * vq μ τ 0 + bm 0) (pos (0 - τ) + pos (0 - μ)) 0 0 (flat μ τ 0) := by
  obtain ⟨rfl, rfl⟩ : (τ = 0 ∧ μ = 0) := by omega
  exact Or.inl (by unfold Best; omega)
theorem small_01 {μ τ : Int} (hd : μ + τ + 1 = 0) (g : τ ≤ 1) (g' : μ ≤ 1) : Best 0 μ τ 1 ∨ Mar (2 * vq μ τ 1 + bm 1) (pos (1 - τ) + pos (1 - μ)) 3 1 (flat μ τ 1) := by
  rcases (by omega : (τ = -2 ∧ μ = 1) ∨ (τ = -1 ∧ μ = 0) ∨ (τ = 0 ∧ μ = -1) ∨ (τ = 1 ∧ μ = -2)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (by decide)
  · exact Or.inl (by unfold Best; omega)
  · exact Or.inl (by unfold Best; omega)
  · exact Or.inr (by decide)
theorem small_02 {μ τ : Int} (hd : μ + τ + 2 = 0) (g : τ ≤ 2) (g' : μ ≤ 2) : Best 0 μ τ 2 ∨ Mar (2 * vq μ τ 2 + bm 2) (pos (2 - τ) + pos (2 - μ)) 6 3 (flat μ τ 2) := by
  rcases (by omega : (τ = -4 ∧ μ = 2) ∨ (τ = -3 ∧ μ = 1) ∨ (τ = -2 ∧ μ = 0) ∨ (τ = -1 ∧ μ = -1) ∨ (τ = 0 ∧ μ = -2) ∨ (τ = 1 ∧ μ = -3) ∨ (τ = 2 ∧ μ = -4)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
  · exact Or.inl (by unfold Best; omega)
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
theorem small_10 {μ τ : Int} (hd : μ + τ + 1 = 1) (g : τ ≤ 1) (g' : μ ≤ 1) : Best 1 μ τ 1 ∨ Mar (2 * vq μ τ 1 + bm 1) (pos (1 - τ) + pos (1 - μ)) 2 0 (flat μ τ 1) := by
  rcases (by omega : (τ = -1 ∧ μ = 1) ∨ (τ = 0 ∧ μ = 0) ∨ (τ = 1 ∧ μ = -1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (by decide)
  · exact Or.inl (by unfold Best; omega)
  · exact Or.inr (by decide)
theorem small_11 {μ τ : Int} (hd : μ + τ + 2 = 1) (g : τ ≤ 2) (g' : μ ≤ 2) : Best 1 μ τ 2 ∨ Mar (2 * vq μ τ 2 + bm 2) (pos (2 - τ) + pos (2 - μ)) 5 2 (flat μ τ 2) := by
  rcases (by omega : (τ = -3 ∧ μ = 2) ∨ (τ = -2 ∧ μ = 1) ∨ (τ = -1 ∧ μ = 0) ∨ (τ = 0 ∧ μ = -1) ∨ (τ = 1 ∧ μ = -2) ∨ (τ = 2 ∧ μ = -3)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
  · exact Or.inl (by unfold Best; omega)
  · exact Or.inl (by unfold Best; omega)
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
theorem small_12 {μ τ : Int} (hd : μ + τ + 3 = 1) (g : τ ≤ 3) (g' : μ ≤ 3) : Best 1 μ τ 3 ∨ Mar (2 * vq μ τ 3 + bm 3) (pos (3 - τ) + pos (3 - μ)) 8 5 (flat μ τ 3) := by
  rcases (by omega : (τ = -5 ∧ μ = 3) ∨ (τ = -4 ∧ μ = 2) ∨ (τ = -3 ∧ μ = 1) ∨ (τ = -2 ∧ μ = 0) ∨ (τ = -1 ∧ μ = -1) ∨ (τ = 0 ∧ μ = -2) ∨ (τ = 1 ∧ μ = -3) ∨ (τ = 2 ∧ μ = -4) ∨ (τ = 3 ∧ μ = -5)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
  · exact Or.inl (by unfold Best; omega)
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
theorem small_20 {μ τ : Int} (hd : μ + τ + 1 = 2) (g : τ ≤ 1) (g' : μ ≤ 1) : Best 2 μ τ 1 ∨ Mar (2 * vq μ τ 1 + bm 1) (pos (1 - τ) + pos (1 - μ)) 1 0 (flat μ τ 1) := by
  rcases (by omega : (τ = 0 ∧ μ = 1) ∨ (τ = 1 ∧ μ = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (by unfold Best; omega)
  · exact Or.inl (by unfold Best; omega)
theorem small_21 {μ τ : Int} (hd : μ + τ + 2 = 2) (g : τ ≤ 2) (g' : μ ≤ 2) : Best 2 μ τ 2 ∨ Mar (2 * vq μ τ 2 + bm 2) (pos (2 - τ) + pos (2 - μ)) 4 1 (flat μ τ 2) := by
  rcases (by omega : (τ = -2 ∧ μ = 2) ∨ (τ = -1 ∧ μ = 1) ∨ (τ = 0 ∧ μ = 0) ∨ (τ = 1 ∧ μ = -1) ∨ (τ = 2 ∧ μ = -2)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
  · exact Or.inl (by unfold Best; omega)
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
theorem small_22 {μ τ : Int} (hd : μ + τ + 3 = 2) (g : τ ≤ 3) (g' : μ ≤ 3) : Best 2 μ τ 3 ∨ Mar (2 * vq μ τ 3 + bm 3) (pos (3 - τ) + pos (3 - μ)) 7 4 (flat μ τ 3) := by
  rcases (by omega : (τ = -4 ∧ μ = 3) ∨ (τ = -3 ∧ μ = 2) ∨ (τ = -2 ∧ μ = 1) ∨ (τ = -1 ∧ μ = 0) ∨ (τ = 0 ∧ μ = -1) ∨ (τ = 1 ∧ μ = -2) ∨ (τ = 2 ∧ μ = -3) ∨ (τ = 3 ∧ μ = -4)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
  · exact Or.inl (by unfold Best; omega)
  · exact Or.inl (by unfold Best; omega)
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)

/-- **All other sizes** -/
theorem sizes_far {μ τ β d : Int} (hd : μ + τ + β = d) (d0 : 0 ≤ d ∧ d ≤ 2) :
    Best d μ τ β ∨ ∃ G Q : Int, Tgt d G Q ∧ Mar (2 * vq μ τ β + bm β) (pos (β - τ) + pos (β - μ)) G Q (flat μ τ β) := by
  have b0 := bm_nonneg β
  have t1 := tangent μ
  have t2 := tangent τ
  have t3 := tangent β
  by_cases g : τ ≤ β <;> by_cases g' : μ ≤ β
  · -- `B_{c+2}` is the smallest group
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
    · rcases (by omega : β = 0 ∨ β = 1 ∨ β = 2 ∨ 3 ≤ β) with f | f | f | f
      · subst f
        exact (small_00 hd g g').imp id fun e => ⟨0, 0, by unfold Tgt; omega, e⟩
      · subst f
        exact (small_01 hd g g').imp id fun e => ⟨3, 1, by unfold Tgt; omega, e⟩
      · subst f
        exact (small_02 hd g g').imp id fun e => ⟨6, 3, by unfold Tgt; omega, e⟩
      · exact Or.inr ⟨6, 3, by unfold Tgt; omega, big_0 hd g g' f⟩
    · rcases (by omega : β = 1 ∨ β = 2 ∨ β = 3 ∨ 4 ≤ β) with f | f | f | f
      · subst f
        exact (small_10 hd g g').imp id fun e => ⟨2, 0, by unfold Tgt; omega, e⟩
      · subst f
        exact (small_11 hd g g').imp id fun e => ⟨5, 2, by unfold Tgt; omega, e⟩
      · subst f
        exact (small_12 hd g g').imp id fun e => ⟨8, 5, by unfold Tgt; omega, e⟩
      · exact Or.inr ⟨8, 5, by unfold Tgt; omega, big_1 hd g g' f⟩
    · rcases (by omega : β = 1 ∨ β = 2 ∨ β = 3 ∨ 4 ≤ β) with f | f | f | f
      · subst f
        exact (small_20 hd g g').imp id fun e => ⟨1, 0, by unfold Tgt; omega, e⟩
      · subst f
        exact (small_21 hd g g').imp id fun e => ⟨4, 1, by unfold Tgt; omega, e⟩
      · subst f
        exact (small_22 hd g g').imp id fun e => ⟨7, 4, by unfold Tgt; omega, e⟩
      · exact Or.inr ⟨7, 4, by unfold Tgt; omega, big_2 hd g g' f⟩
  · -- `B_c` is smaller
    right
    have n1 := t2 (-1)
    have n2 := t2 (-2)
    have n3 := t2 (-3)
    have n4 := t2 (-4)
    have n0 := mul_pred_nonneg τ
    unfold vq flat Mar Tgt
    rw [ite_eq_right (fun e => g' e.2), ite_eq_left g, ite_eq_right (by omega)]
    have p1 : pos (β - τ) = β - τ := by unfold pos; omega
    have p2 : pos (β - μ) = 0 := by unfold pos; omega
    rw [p1, p2]
    generalize τ * (τ - 1) = y at *
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
    · rcases (by omega : β = τ ∨ τ + 1 ≤ β) with f | f
      · exact ⟨0, 0, by omega, by omega⟩
      · exact ⟨3, 1, by omega, by omega⟩
    · exact ⟨2, 0, by omega, by omega⟩
    · rcases (by omega : β = τ ∨ (β = τ + 1 ∧ τ ≤ -1) ∨ τ + 2 ≤ β) with f | f | f
      · exact ⟨1, 0, by omega, by omega⟩
      · exact ⟨1, 0, by omega, by omega⟩
      · exact ⟨4, 1, by omega, by omega⟩
  · -- `B_{c+1}` is smaller
    right
    have n1 := t1 (-1)
    have n2 := t1 (-2)
    have n3 := t1 (-3)
    have n4 := t1 (-4)
    have n0 := mul_pred_nonneg μ
    unfold vq flat Mar Tgt
    rw [ite_eq_right (fun e => g e.1), ite_eq_right g, ite_eq_left g', ite_eq_right (by omega)]
    have p1 : pos (β - τ) = 0 := by unfold pos; omega
    have p2 : pos (β - μ) = β - μ := by unfold pos; omega
    rw [p1, p2]
    generalize μ * (μ - 1) = y at *
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
    · rcases (by omega : β = μ ∨ μ + 1 ≤ β) with f | f
      · exact ⟨0, 0, by omega, by omega⟩
      · exact ⟨3, 1, by omega, by omega⟩
    · exact ⟨2, 0, by omega, by omega⟩
    · rcases (by omega : β = μ ∨ (β = μ + 1 ∧ μ ≤ -1) ∨ μ + 2 ≤ β) with f | f | f
      · exact ⟨1, 0, by omega, by omega⟩
      · exact ⟨1, 0, by omega, by omega⟩
      · exact ⟨4, 1, by omega, by omega⟩
  · -- both other groups are smaller
    right
    have b1 : β ≤ -1 → 2 ≤ bm β := fun e => by
      have := Int.mul_le_mul (by unfold pos; omega : 1 ≤ pos (-β)) (by unfold pos; omega : 2 ≤ pos (-β) + 1) (by decide) (pos_nonneg _)
      unfold bm; omega
    unfold vq flat Mar Tgt
    rw [ite_eq_right (fun e => g e.1), ite_eq_right g, ite_eq_right g', ite_eq_right (by omega)]
    have p1 : pos (β - τ) = 0 := by unfold pos; omega
    have p2 : pos (β - μ) = 0 := by unfold pos; omega
    rw [p1, p2]
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
    · exact ⟨0, 0, by omega, by omega⟩
    · exact ⟨2, 0, by omega, by omega⟩
    · exact ⟨1, 0, by omega, by omega⟩

/-! ## Numbers -/
/-- the margin inside the range `Y / 2 ≤ b ≤ 21 Y / 8` -/
theorem mix_num {N g G Q H b Y : Int} (r1 : Y ≤ 2 * b) (r2 : 8 * b ≤ 21 * Y) (h : Mar N g G Q H) : Y * (900 + N + g) ≤ 8000 * (b * (G - g)) + 1000 * ((4 * N - 16 * Q) * Y) - 2680 * (H * b) := by
  obtain ⟨h1, h2⟩ := h
  have k1 := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ 21 * Y - 8 * b)
  have k2 := Int.mul_le_mul_of_nonneg_left h2 (by omega : 0 ≤ 4 * (2 * b - Y))
  have e1 : (21 * Y - 8 * b) * (900 + N + g) + 4 * (2 * b - Y) * (900 + N + g) = 17 * (Y * (900 + N + g)) := by grind
  have e2 : (21 * Y - 8 * b) * (1000 * (4 * (G - g) + (4 * N - 16 * Q)) - 1340 * H) + 4 * (2 * b - Y) * (1000 * (21 * (G - g) + (4 * N - 16 * Q)) - 7035 * H) =
      17 * (8000 * (b * (G - g)) + 1000 * ((4 * N - 16 * Q) * Y) - 2680 * (H * b)) := by grind
  omega
/-- the comparison of the drawing with the formula for `q` special edges at both corners -/
theorem far_sum {T C W cr mx a b k l q u u' β δ P E G Q H Z : Int} (hk : 0 ≤ k) (hl : 0 ≤ l) (hu : 0 ≤ u) (hu' : 0 ≤ u') (hG : 0 ≤ G)
    (m1 : T + 4 * ((a - 1) * (k * k + l * l)) - 4 * ((k + l) * b) - 4 * ((a - 1) * (k * u + l * u')) + 4 * ((k + l) * β) + 4 * (k * l) + P ≤ 4 * C + cr + 4 * mx + 4 * E)
    (m2 : 4 * C + W < T) (m3 : 8 * (q * b) - 8 * ((a - 1) * (q * q)) + 4 * (G * ((a - 1) * q)) - 3 * (q * q) - 32 * q - 4 - 4 * (Q * (a * a)) ≤ W)
    (quad : -(8 * a) ≤ 4 * (a * (k * k + l * l)) - 4 * ((k + l) * b) + 8 * (q * b) - 8 * (a * (q * q))) (h1 : 2 * (a * k) ≤ b + δ) (h2 : 2 * (a * l) ≤ b + δ) (h3 : b ≤ 2 * (a * q) + 2 * a)
    (near : Z ≤ q * q + 3 * δ + 3 * a) (hM : k * k + l * l - k * l ≤ Z) (hmx : 4 * mx ≤ Z + H * Z) :
    P + 2 * (b * (G - (u + u'))) - 2 * (δ * (u + u')) - 4 * (Q * (a * a)) - H * Z < cr + 4 * E + 23 * a + 15 * δ + 4 * (G * a) + 4 * (G * q) + 32 * q + 4 - 4 * ((k + l) * β) := by
  have p1 := Int.mul_le_mul_of_nonneg_right h1 hu
  have p2 := Int.mul_le_mul_of_nonneg_right h2 hu'
  have p3 := Int.mul_le_mul_of_nonneg_left h3 hG
  have p4 := Int.mul_nonneg hk hu
  have p5 := Int.mul_nonneg hl hu'
  have e1 : 2 * (a * k) * u = 2 * (a * (k * u)) := by grind
  have e2 : 2 * (a * l) * u' = 2 * (a * (l * u')) := by grind
  have e3 : (b + δ) * u + (b + δ) * u' = b * (u + u') + δ * (u + u') := by grind
  have e4 : (a - 1) * (k * u + l * u') = a * (k * u) + a * (l * u') - k * u - l * u' := by grind
  have e5 : (a - 1) * (k * k + l * l) = a * (k * k + l * l) - k * k - l * l := by grind
  have e6 : (a - 1) * (q * q) = a * (q * q) - q * q := by grind
  have e7 : G * ((a - 1) * q) = G * (a * q) - G * q := by grind
  have e8 : G * (2 * (a * q) + 2 * a) = 2 * (G * (a * q)) + 2 * (G * a) := by grind
  have e9 : b * (G - (u + u')) = G * b - b * (u + u') := by grind
  rw [e1] at p1
  rw [e2] at p2
  rw [e8] at p3
  rw [e4, e5] at m1
  rw [e6, e7] at m3
  rw [e9]
  omega
/-- **All other sizes** need more crossings than the formula. -/
theorem other_sizes_num {T C W cr mx a b k l q u u' β δ P E G Q H Z N x J : Int} (hk : 0 ≤ k) (hl : 0 ≤ l) (hq : 0 ≤ q) (hu : 0 ≤ u) (hu' : 0 ≤ u') (hG : 0 ≤ G ∧ G ≤ 8) (hN : 0 ≤ N) (hx : 100000 ≤ x) (ha : 1000000 ≤ a) (δ0 : 0 ≤ δ) (hH : H = 0 ∨ H = 1)
    (m1 : T + 4 * ((a - 1) * (k * k + l * l)) - 4 * ((k + l) * b) - 4 * ((a - 1) * (k * u + l * u')) + 4 * ((k + l) * β) + 4 * (k * l) + P ≤ 4 * C + cr + 4 * mx + 4 * E)
    (m2 : 4 * C + W < T) (m3 : 8 * (q * b) - 8 * ((a - 1) * (q * q)) + 4 * (G * ((a - 1) * q)) - 3 * (q * q) - 32 * q - 4 - 4 * (Q * (a * a)) ≤ W)
    (quad : -(8 * a) ≤ 4 * (a * (k * k + l * l)) - 4 * ((k + l) * b) + 8 * (q * b) - 8 * (a * (q * q))) (h1 : 2 * (a * k) ≤ b + δ) (h2 : 2 * (a * l) ≤ b + δ) (h3 : b ≤ 2 * (a * q) + 2 * a)
    (near : Z ≤ q * q + 3 * δ + 3 * a) (hM : k * k + l * l - k * l ≤ Z) (hmx : 4 * mx ≤ Z + H * Z) (Zb : 100 * Z ≤ 67 * b)
    (hP : N * ((x - 6) * (a * a)) ≤ x * P) (key : a * a * (900 + N + (u + u')) ≤ 8000 * (b * (G - (u + u'))) + 1000 * ((4 * N - 16 * Q) * (a * a)) - 2680 * (H * b))
    (r2 : 8 * b ≤ 21 * (a * a)) (hE : E ≤ k + l) (ka : k ≤ 2 * a) (la : l ≤ 2 * a) (qa : q ≤ 2 * a) (xδ : x * δ ≤ b) (xc : x * cr ≤ b) (hβ : -J ≤ β) (J0 : 0 ≤ J) (xJ : x * (a * J) ≤ b) : False := by
  have s := far_sum hk hl hu hu' hG.1 m1 m2 m3 quad h1 h2 h3 near hM hmx
  obtain ⟨g, hg⟩ : ∃ g, g = u + u' := ⟨_, rfl⟩
  rw [← hg] at s key
  have g0 : 0 ≤ g := by omega
  obtain ⟨Y, hY⟩ : ∃ Y, Y = a * a := ⟨_, rfl⟩
  have Ya : 1000000 * a ≤ Y := by rw [hY]; exact Int.mul_le_mul_of_nonneg_right ha (by omega)
  rw [← hY] at s key hP r2
  -- the term with `H`
  have hz : 4000 * (H * Z) ≤ 2680 * (H * b) := by
    rcases hH with rfl | rfl <;> omega
  -- the small terms
  have g1 : G * a ≤ 8 * a := Int.mul_le_mul_of_nonneg_right hG.2 (by omega)
  have g2 : G * q ≤ 8 * q := Int.mul_le_mul_of_nonneg_right hG.2 hq
  have g3 : -(4 * (a * J)) ≤ (k + l) * β := by
    have q1 := Int.mul_nonneg (by omega : 0 ≤ k + l) (by omega : 0 ≤ β + J)
    have q2 := Int.mul_le_mul_of_nonneg_right (by omega : k + l ≤ 4 * a) J0
    have e1 : (k + l) * (β + J) = (k + l) * β + (k + l) * J := Int.mul_add _ _ _
    have e2 : 4 * a * J = 4 * (a * J) := Int.mul_assoc _ _ _
    omega
  obtain ⟨err, herr⟩ : ∃ err, err = cr + 4 * E + 23 * a + 15 * δ + 4 * (G * a) + 4 * (G * q) + 32 * q + 4 - 4 * ((k + l) * β) := ⟨_, rfl⟩
  rw [← herr] at s
  have xx : ∀ y, x * y ≤ b → 100000 * y ≤ b ∨ y ≤ 0 := fun y hy => by
    rcases (by omega : y ≤ 0 ∨ 0 ≤ y) with f | f
    · exact Or.inr f
    · exact Or.inl (Int.le_trans (Int.mul_le_mul_of_nonneg_right hx f) hy)
  have aJ := Int.mul_nonneg (by omega : 0 ≤ a) J0
  have small : 40 * err ≤ 9 * Y := by
    have i1 := xx _ xδ
    have i2 := xx _ xc
    have i3 := xx _ xJ
    rw [herr]
    omega
  -- everything times `x`
  have NY := Int.mul_nonneg hN (by omega : 0 ≤ Y)
  have gY := Int.mul_nonneg g0 (by omega : 0 ≤ Y)
  have s2 : 4000 * P - 8000 * (δ * g) + Y * (900 + N + g) - 4000 * (N * Y) < 900 * Y := by
    have e1 : (4 * N - 16 * Q) * Y = 4 * (N * Y) - 16 * (Q * Y) := by grind
    rw [e1] at key
    omega
  have s3 := Int.mul_lt_mul_of_pos_left s2 (by omega : 0 < x)
  have e2 : x * (4000 * P - 8000 * (δ * g) + Y * (900 + N + g) - 4000 * (N * Y)) = 4000 * (x * P) - 8000 * (x * δ * g) + (900 * (x * Y) + x * (N * Y) + x * (g * Y)) - 4000 * (x * (N * Y)) := by grind
  have e3 : N * ((x - 6) * Y) = x * (N * Y) - 6 * (N * Y) := by grind
  have e4 : x * (900 * Y) = 900 * (x * Y) := Int.mul_left_comm _ _ _
  have s4 := Int.mul_le_mul_of_nonneg_right xδ g0
  have s5 := Int.mul_le_mul_of_nonneg_right r2 g0
  have s6 := Int.mul_le_mul_of_nonneg_right hx NY
  have s7 := Int.mul_le_mul_of_nonneg_right hx gY
  have e5 : 8 * b * g = 8 * (b * g) := Int.mul_assoc _ _ _
  have e6 : 21 * Y * g = 21 * (g * Y) := by grind
  rw [e2, e4] at s3
  rw [e3] at hP
  rw [e5, e6] at s5
  omega
end BookCrossing.Stable
