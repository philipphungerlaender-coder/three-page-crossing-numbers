import BookCrossing.Finite.Cost
import BookCrossing.K6.Exact.Pack
/-!
A search through all sets of up to 7 types of small cost, written for evaluation by the kernel.

* A function on the types is one number with digits of 9 bits, a subset is a number with marks at the highest bits of these digits.
* Every set is reached only once: its last element has the greatest cost, and the greatest index among the elements of the same cost (`Canon`).
* `w = 9 N` for `N` types, `O`, `H` have the digits 1 and 256, `M = 2 ^ w - 1`, the number `R` contains the rows of the cost matrix, and `E` has the digits `255 + D y y`.
* `p`, `TB`: table for the index of a single mark. The result is checked where it is used.
-/
namespace BookCrossing.Finite

/-- evaluates `n` before `f` is applied -/
noncomputable def force {α : Type} (n : Nat) (f : Nat → α) : α := Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n
/-- conjunction, disjunction and implication that skip the second part if possible -/
noncomputable def an (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b a
noncomputable def oo (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) b true a
noncomputable def im (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) true b a
def pos (p TB L : Nat) : Nat := Nat.land (Nat.shiftRight TB (Nat.mul 8 (Nat.mod L p))) 255
def bit (s : Nat) : Nat := Nat.pow 2 (Nat.add (Nat.mul 9 s) 8)
/-- `proc L s` holds for all marks `L` of `W`; `s` is the index of `L` -/
noncomputable def loop (p TB : Nat) (proc : Nat → Nat → Bool) (fuel : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun W => Nat.beq W 0)
    (fun _ ih W => oo (Nat.beq W 0) (force (Nat.land W (Nat.sub W 1)) fun W1 => force (Nat.xor W W1) fun L => force (pos p TB L) fun s => an (Nat.beq L (bit s)) (an (proc L s) (ih W1)))) fuel
/-- marks of the digits that are at least `b` -/
def geq (O H u b : Nat) : Nat := Nat.land (Nat.add u (Nat.mul (Nat.sub 256 b) O)) H
/-- marks of the digits that are at most `b` -/
def leq (O H v b : Nat) : Nat := Nat.xor H (geq O H v (Nat.succ b))
/-- the row of the type `s` -/
def row (w M R s : Nat) : Nat := Nat.land (Nat.shiftRight R (Nat.mul w s)) M
/-- the digit with the index `s` -/
def dg (v s : Nat) : Nat := Nat.land (Nat.shiftRight v (Nat.mul 9 s)) 511
/-- test for a set of 7 types with cost `c` and costs `v` of all types: the cost is at least `lo`, and at least `hi` with every further type -/
noncomputable def leaf (O H lo hi c v : Nat) : Bool := an (Nat.ble lo c) (Nat.beq (geq O H v (Nat.sub hi c)) H)
/-- the new type with the mark `L` and the cost `d` has the greatest cost, `v'` are the costs with the new set and `B` marks the old elements -/
noncomputable def canon (O E B L d v' : Nat) : Bool := Nat.beq (Nat.land (Nat.sub (Nat.add (Nat.add E (Nat.mul d O)) (Nat.div (Nat.mul 2 L) 511)) v') B) B
/-- the types that are tested as next element of a set with cost `c` and costs `v`, for the bound `k`; `u` are the costs without the last element, which had the cost `d` -/
def next (O H k c v u d : Nat) : Nat := Nat.land (geq O H u d) (leq O H v (Nat.sub k c))
/-- the last step, from 6 to 7 elements -/
noncomputable def last (w p TB O H M R lo hi k c v u d : Nat) : Bool :=
  loop p TB (fun _ s => force (dg v s) fun e => leaf O H lo hi (Nat.add c e) (Nat.add v (row w M R s))) (Nat.succ w) (next O H k c v u d)
/-- one step: the type `s` with the mark `L` is added -/
noncomputable def child (w O M R E : Nat) (ih : Nat → Nat → Nat → Nat → Nat → Bool) (c v B L s : Nat) : Bool :=
  force (dg v s) fun e => force (Nat.add v (row w M R s)) fun v' => im (canon O E B L e v') (force (Nat.add c e) fun c' => ih c' v' v e (Nat.lor B L))
/-- the search; `Ks` and `k` are the bounds for the cost of the sets with one more element, two more elements, ... -/
noncomputable def dfs (w p TB O H M R E lo hi k : Nat) (Ks : List Nat) : Nat → Nat → Nat → Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Bool) (fun c v u d _ => last w p TB O H M R lo hi k c v u d)
    (fun k' _ ih c v u d B => loop p TB (child w O M R E ih c v B) (Nat.succ w) (next O H k' c v u d)) Ks
/-- marks of the indices in `[a, b)` -/
def range (H a b : Nat) : Nat := Nat.land H (Nat.xor (Nat.sub (Nat.pow 2 (Nat.mul 9 b)) 1) (Nat.sub (Nat.pow 2 (Nat.mul 9 a)) 1))
/-- all sets whose first element is `t` and whose second element is in `[a, b)` -/
noncomputable def part (w p TB O H M R E lo hi k k' : Nat) (Ks : List Nat) (t a b : Nat) : Bool :=
  force (row w M R t) fun v => loop p TB (child w O M R E (dfs w p TB O H M R E lo hi k Ks) 0 v (bit t)) (Nat.succ w) (Nat.land (range H a b) (next O H k' 0 v 0 0))
/-- several parts -/
noncomputable def parts (w p TB O H M R E lo hi k k' : Nat) (Ks : List Nat) (L : List (Nat × Nat × Nat)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => an (part w p TB O H M R E lo hi k k' Ks x.1 x.2.1 x.2.2) ih) L
/-- every pair of a first and a second element belongs to a part -/
def cover (N : Nat) (L : List (Nat × Nat × Nat)) : Bool :=
  (List.range N).all fun s => (List.range N).all fun t => L.any fun x => Nat.beq x.1 s && (Nat.ble x.2.1 t && Nat.blt t x.2.2)
end BookCrossing.Finite
