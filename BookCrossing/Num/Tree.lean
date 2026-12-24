/-! Tables indexed by the subsets of `{0, …, d - 1}`, stored as perfect binary trees. -/
namespace BookCrossing

/-- perfect binary tree of depth `d` with leaves in `α` -/
def T (α : Type) : Nat → Type
  | 0 => α
  | d + 1 => T α d × T α d

/-- the leaf that belongs to the set `s` (level `d + 1` decides about the element `d`) -/
def look {α : Type} : (d : Nat) → T α d → (Nat → Bool) → α
  | 0, t, _ => t
  | d + 1, t, s => look d (bif s d then t.2 else t.1) s

theorem look_congr {α : Type} : ∀ (d : Nat) (t : T α d) (s s' : Nat → Bool), (∀ i, i < d → s i = s' i) → look d t s = look d t s'
  | 0, _, _, _, _ => rfl
  | d + 1, t, s, s', h => by
    show look d (bif s d then t.2 else t.1) s = look d (bif s' d then t.2 else t.1) s'
    rw [h d (Nat.lt_succ_self d)]
    exact look_congr d _ s s' fun i hi => h i (Nat.lt_succ_of_lt hi)
end BookCrossing
