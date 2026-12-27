import BookCrossing.Square.Typical
/-!
# A part of a group

The vertices of a part `z` of a group, in the same order, are again a group (`Ord.only`).
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {n m : Nat} {J : Fin n → Nat} {I : Fin m → Nat} {Rb : Fin n → Fin n → Bool} {Ra : Fin m → Fin m → Bool}
/-- the group `0` consists of the vertices in `z`, and all others are alone -/
def onlyz (z : Fin n → Bool) (v : Fin n) : Nat := bif z v then 0 else v.val + 1
theorem onlyz_beq (z : Fin n → Bool) (v : Fin n) : Nat.beq (onlyz z v) 0 = z v := by
  unfold onlyz; cases z v <;> rfl
theorem Ord.only (h : Ord J Rb) {z : Fin n → Bool} {j : Nat} (hz : ∀ v, z v = true → J v = j) : Ord (onlyz z) fun v w => Rb v w && (z v && z w) where
  grp v w r := by
    simp only [Bool.and_eq_true] at r
    unfold onlyz; rw [r.2.1, r.2.2]; rfl
  tot v w e := by
    cases a : z v <;> cases b : z w <;> unfold onlyz at e <;> rw [a, b] at e <;> simp only [Bool.cond_true, Bool.cond_false] at e
    · exact Or.inl (Fin.ext (by omega))
    · omega
    · omega
    · rcases h.tot v w ((hz v a).trans (hz w b).symm) with g | g | g
      · exact Or.inl g
      · exact Or.inr (Or.inl (by rw [g]; rfl))
      · exact Or.inr (Or.inr (by rw [g]; rfl))
  asy v w r := by
    simp only [Bool.and_eq_true] at r
    rw [h.asy v w r.1]; rfl
  tra u v w r1 r2 := by
    simp only [Bool.and_eq_true] at r1 r2 ⊢
    exact ⟨h.tra u v w r1.1 r2.1, r1.2.1, r2.2.2⟩
end
end BookCrossing.Stable
