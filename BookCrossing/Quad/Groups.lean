import BookCrossing.Near.Defs
import BookCrossing.Quad.Local
/-!
# The groups and the wrong edges of a drawing, as truth values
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
theorem not_lt {x y : Nat} (h : x ≠ y) : (!decide (x < y)) = decide (y < x) := by
  by_cases e : x < y
  · rw [decide_eq_true e, decide_eq_false (by omega : ¬ y < x)]; rfl
  · rw [decide_eq_false e, decide_eq_true (by omega : y < x)]; rfl

section
variable {m n : Nat} (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat)
/-- `v` is left of `w` in the same group -/
def LB (v w : Fin n) : Bool := lefB (sb v) (sb w) (decide (D.b v < D.b w))
/-- `s` is left of `t` in the same group -/
def LA (s t : Fin m) : Bool := lefA (sa s) (sa t) (decide (D.a s < D.a t))
/-- `v` and `s` are in the wrong order -/
def IV (v : Fin n) (s : Fin m) : Bool := invS (sb v) (sa s) (decide (D.b v < D.a s))
/-- `v s` is a wrong edge between opposite groups -/
def OP (v : Fin n) (s : Fin m) : Bool := Nat.beq (ga sa s) (pl (gb sb v) 1) && !Nat.beq (off D sb sa v s) 0
/-- letter of `s` in the word of the pair `v, w` -/
def WB (v w : Fin n) (s : Fin m) : Nat := wB (gb sb v) (ga sa s) (off D sb sa v s) (off D sb sa w s)
/-- letter of `v` in the word of the pair `s, t` -/
def WA (s t : Fin m) (v : Fin n) : Nat := wA (ga sa s) (gb sb v) (off D sb sa v s) (off D sb sa v t)
theorem off_lt (v : Fin n) (s : Fin m) : off D sb sa v s < 3 := Nat.mod_lt _ (by decide)
theorem gb_lt (v : Fin n) : gb sb v < 3 := Nat.mod_lt _ (by decide)

variable {D sb sa}
theorem LB_iff (v w : Fin n) : LB D sb v w = true ↔ lb D sb v w := by
  unfold LB lefB lb
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff, beq_iff, beq_iff, decide_eq_true_iff]
theorem LA_iff (s t : Fin m) : LA D sa s t = true ↔ la D sa s t := by
  unfold LA lefA la
  rw [Bool.and_eq_true, beq_iff, decide_eq_true_iff]
theorem IV_iff (v : Fin n) (s : Fin m) : IV D sb sa v s = true ↔ inv D sb sa v s := by
  unfold IV invS inv
  rw [not_lt (D.ab s v).symm, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff, beq_iff, decide_eq_true_iff, decide_eq_true_iff]
theorem LB_rev {v w : Fin n} (h : v ≠ w) : lefB (sb w) (sb v) (!decide (D.b v < D.b w)) = LB D sb w v := by
  unfold LB; rw [not_lt fun e => h (D.b_inj _ _ e)]
theorem LA_rev {s t : Fin m} (h : s ≠ t) : lefA (sa t) (sa s) (!decide (D.a s < D.a t)) = LA D sa t s := by
  unfold LA; rw [not_lt fun e => h (D.a_inj _ _ e)]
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
