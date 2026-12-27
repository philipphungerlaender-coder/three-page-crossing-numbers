import BookCrossing.Cyclic.Swap
import BookCrossing.Cyclic.Compact
/-! Reversal of the order of the a-vertices in a packed table. As in `Compact.lean`, nothing has to be proved about these functions. -/
namespace BookCrossing.Cyclic

/-- digits with the value `p` at the element `i` and the value `q` at the element `j` -/
noncomputable def two (v m i j X p q : Nat) : Nat := Nat.land (Nat.land X (msk v i p (Nat.sub (Nat.pow 2 v) 1) m)) (msk v j q (Nat.sub (Nat.pow 2 v) 1) m)
/-- exchange of the elements `i` and `j`, where `i < j` -/
noncomputable def exch (v m i j X : Nat) : Nat :=
  let s := Nat.mul v (Nat.sub (Nat.pow 3 j) (Nat.pow 3 i))
  let a := Nat.add (two v m i j X 1 0) (two v m i j X 2 1)
  let b := two v m i j X 2 0
  let c := Nat.add (two v m i j X 0 1) (two v m i j X 1 2)
  let d := two v m i j X 0 2
  Nat.add (Nat.sub X (Nat.add (Nat.add a b) (Nat.add c d))) (Nat.add (Nat.add (Nat.shiftLeft a s) (Nat.shiftLeft b (Nat.mul 2 s))) (Nat.add (Nat.shiftRight c s) (Nat.shiftRight d (Nat.mul 2 s))))
/-- reversal of the order of all `m` elements -/
noncomputable def rev3 (v m X : Nat) : Nat := Nat.rec (motive := fun _ => Nat) X (fun i ih => exch v m i (Nat.sub (Nat.sub m 1) i) ih) (Nat.div m 2)
end BookCrossing.Cyclic
