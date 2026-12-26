import BookCrossing.Stable.Point
import BookCrossing.Stable.Swap
/-!
# The groups of a drawing that is close to the normal drawing
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem bool_false {p : Bool} {q : Prop} (h : p = true ↔ q) (e : ¬ q) : p = false := Bool.eq_false_iff.2 fun g => e (h.1 g)
theorem count_su {n : Nat} (p : Fin n → Prop) [DecidablePred p] (q : Fin n → Bool) (h : ∀ i, q i = true ↔ p i) : (count p : Int) = su fun i => bi (q i) := by
  unfold count sumFin su
  rw [sum_eq_lsum]
  refine lsum_ext (fun i => ?_) _
  by_cases e : p i
  · rw [ite_eq_left e, bi_true ((h i).2 e)]; rfl
  · rw [ite_eq_right e, bi_false (bool_false (h i) e)]; rfl
theorem beq_iff {x y : Nat} : Nat.beq x y = true ↔ x = y := ⟨Nat.eq_of_beq_eq_true, fun h => by rw [h]; exact Nat.beq_refl _⟩
theorem not_beq_iff {x y : Nat} : (!Nat.beq x y) = true ↔ x ≠ y := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true, beq_iff]
theorem gs_count {n : Nat} (J : Fin n → Nat) (j : Nat) : (count (fun w => J w = j) : Int) = gs J j := count_su _ _ fun _ => beq_iff

section
variable {m n : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
theorem LB_iff (v w : Fin n) : LB D sb v w = true ↔ lb D sb v w := by
  unfold LB lefB lb
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff, beq_iff, beq_iff, decide_eq_true_iff]
theorem LA_iff (s t : Fin m) : LA D sa s t = true ↔ la D sa s t := by
  unfold LA lefA la
  rw [Bool.and_eq_true, beq_iff, decide_eq_true_iff]
theorem IV_iff (v : Fin n) (s : Fin m) : IV D sb sa v s = true ↔ inv D sb sa v s := by
  unfold IV invS inv
  rw [not_lt (D.ab s v).symm, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff, beq_iff, decide_eq_true_iff, decide_eq_true_iff]
theorem ord_b (rb : ∀ v, sb v = 0 ∨ sb v = 2 ∨ sb v = 4 ∨ sb v = 6) : Ord (gb sb) (LB D sb) where
  grp v w h := by
    have h := (LB_iff v w).1 h
    unfold lb at h; unfold gb
    rcases h with h | h
    · rw [h.1]
    · rw [h.1, h.2]
  tot v w h := by
    rw [LB_iff, LB_iff]
    unfold gb at h; unfold lb
    by_cases e : v = w
    · exact Or.inl e
    · have ne : D.b v ≠ D.b w := fun g => e (D.b_inj _ _ g)
      have := rb v; have := rb w
      right; omega
  asy v w h := by
    have h := (LB_iff v w).1 h
    cases e : LB D sb w v
    · rfl
    · have g := (LB_iff w v).1 e
      unfold lb at h g; omega
  tra u v w h1 h2 := by
    rw [LB_iff] at h1 h2 ⊢
    unfold lb at h1 h2 ⊢; omega
theorem ord_a (ra : ∀ s, sa s = 1 ∨ sa s = 3 ∨ sa s = 5) : Ord (ga sa) (LA D sa) where
  grp v w h := by
    have h := (LA_iff v w).1 h
    unfold ga; rw [h.1]
  tot v w h := by
    rw [LA_iff, LA_iff]
    unfold ga at h; unfold la
    by_cases e : v = w
    · exact Or.inl e
    · have ne : D.a v ≠ D.a w := fun g => e (D.a_inj _ _ g)
      have := ra v; have := ra w
      right; omega
  asy v w h := by
    have h := (LA_iff v w).1 h
    cases e : LA D sa w v
    · rfl
    · have g := (LA_iff w v).1 e
      unfold la at h g; omega
  tra u v w h1 h2 := by
    rw [LA_iff] at h1 h2 ⊢
    unfold la at h1 h2 ⊢; omega
end
end BookCrossing.Stable
