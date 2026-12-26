import BookCrossing.Weighted.Weights
/-! Compact storage of the tables: numbers with short digits, which the kernel expands to digits of `b` bits.
Nothing has to be proved about these functions; the checks only use the expanded numbers. -/
namespace BookCrossing.Weighted
open BookCrossing.Cyclic

/-- `2 ^ k` copies of `x` at distances of `s` bits -/
noncomputable def rep2 (s x k : Nat) : Nat := Nat.rec (motive := fun _ => Nat) x (fun j ih => Nat.add ih (Nat.shiftLeft ih (Nat.mul s (Nat.pow 2 j)))) k
/-- `3 ^ k` copies of `x` at distances of `s` bits -/
noncomputable def rep3 (s x k : Nat) : Nat := Nat.rec (motive := fun _ => Nat) x (fun j ih => Nat.add ih (Nat.shiftLeft (Nat.add ih (Nat.shiftLeft ih (Nat.mul s (Nat.pow 3 j)))) (Nat.mul s (Nat.pow 3 j)))) k
/-- mask for the lowest parts of `h` bits in `2 ^ k` blocks of `s` bits -/
noncomputable def low2 (s h k : Nat) : Nat := rep2 s (Nat.sub (Nat.pow 2 h) 1) k
noncomputable def low3 (s h k : Nat) : Nat := rep3 s (Nat.sub (Nat.pow 2 h) 1) k
/-- expansion of a number with `2 ^ d` digits of `v` bits to digits of `b` bits: halves, quarters, … are moved apart in all blocks at once; `k` counts the steps -/
noncomputable def wide2 (v b d : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ x => x) (fun j ih k x =>
    let y := Nat.land x (low2 (Nat.mul b (Nat.pow 2 (Nat.succ j))) (Nat.mul v (Nat.pow 2 j)) k)
    ih (Nat.succ k) (Nat.add y (Nat.shiftLeft (Nat.sub x y) (Nat.mul (Nat.sub b v) (Nat.pow 2 j))))) d
/-- the same for `3 ^ d` digits -/
noncomputable def wide3 (v b d : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ x => x) (fun j ih k x =>
    let m := low3 (Nat.mul b (Nat.pow 3 (Nat.succ j))) (Nat.mul v (Nat.pow 3 j)) k
    let y := Nat.land x m
    let z := Nat.land (Nat.shiftRight x (Nat.mul v (Nat.pow 3 j))) m
    ih (Nat.succ k) (Nat.add (Nat.add y (Nat.shiftLeft z (Nat.mul b (Nat.pow 3 j)))) (Nat.shiftLeft (Nat.sub x (Nat.add y (Nat.shiftLeft z (Nat.mul v (Nat.pow 3 j))))) (Nat.mul 2 (Nat.mul (Nat.sub b v) (Nat.pow 3 j)))))) d
end BookCrossing.Weighted
