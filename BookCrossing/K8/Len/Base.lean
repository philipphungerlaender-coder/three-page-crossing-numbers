import BookCrossing.Cyclic.RootStage
import BookCrossing.K8.Opt
import BookCrossing.Cyclic.Reverse
/-! Facts about the clusters that are used for the lists of a fixed length. -/
namespace BookCrossing.K8.Len
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

/-- numbers of the clusters after exchanges of pages -/
def KA : List Nat := [1, 0, 3, 2, 5, 4]
def KB : List Nat := [2, 4, 0, 5, 1, 3]
theorem clu : cluT opt 8 KA KB = true := by decide +kernel
theorem refl8 : Refl 8 := by decide +kernel
theorem opt3 : ∀ e, e ∈ opt → e.p < 3 := by decide +kernel
/-- The expansion of a number with at most `2 ^ d` digits of `v` bits to digits of `b` bits, for `3 v ≤ b`: a product with `1 + 2 ^ s` moves the upper halves of all blocks to their places at once, and a mask removes all other parts.
Nothing has to be proved about this function; the checks only use the expanded numbers. -/
noncomputable def wideB (v b d : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ x => x) (fun j ih k x =>
    ih (Nat.succ k) (Nat.land (Nat.mul x (Nat.add 1 (Nat.pow 2 (Nat.mul (Nat.sub b v) (Nat.pow 2 j))))) (low2 (Nat.mul b (Nat.pow 2 j)) (Nat.mul v (Nat.pow 2 j)) (Nat.succ k)))) d
/-- the tables of a function with values of `v` bits, as digits of `b` bits -/
noncomputable def w1 (v b : Nat) (t : Nat → Nat) (g : Nat) : Nat := wideB v b 13 0 (t g)
/-- the tables of the reflected function -/
noncomputable def w2 (v b : Nat) (t : Nat → Nat) (g : Nat) : Nat := wideB v b 13 0 (rev3 v 8 (t (Nat.mod (Nat.sub 8 g) 8)))
theorem geo8 : Geo 8 := by decide +kernel
end BookCrossing.K8.Len
