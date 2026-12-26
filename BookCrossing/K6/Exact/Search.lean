import BookCrossing.K6.Exact.Row
import BookCrossing.K6.Exact.Tab
import BookCrossing.K6.Exact.Induct
/-!
The two searches. The definitions are written for evaluation by the kernel:

* A function on the 4374 types is one number with 4374 digits of 9 bits. The function in question is the total cost of a type with the elements of the current set, that is, a sum of rows.
* A subset of the 4374 types is a number with marks at the highest bits of these digits.
* A set of types that is built up by a search is a list, the last element first. Its energy is stored as `e = energy + 1`.
-/
namespace BookCrossing.K6.Exact

/-- the digit with index `i` -/
def dig (x i : Nat) : Nat := Nat.land (Nat.shiftRight x (Nat.mul 9 i)) 511
/-- the index of a single mark, from a table; the result is checked where it is used -/
def pos (L : Nat) : Nat := Nat.land (Nat.shiftRight TB (Nat.mul 13 (Nat.mod L 4397))) 8191
/-- the mark at the index `s` -/
def bit (s : Nat) : Nat := Nat.pow 2 (Nat.add (Nat.mul 9 s) 8)
/-- the digit `255 - b` at every index; it lifts digits greater than `b` to at least 256 -/
def thr (b : Nat) : Nat := Nat.mul (Nat.sub 255 b) ONES
/-- marks of the digits greater than `b` -/
def big (g b : Nat) : Nat := Nat.land (Nat.add g (thr b)) HI
/-- conjunction and disjunction that skip the second part if possible -/
noncomputable def an (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b a
noncomputable def oo (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) b true a
/-- `proc` holds at all marks of `W`; finished marks are removed from `acc` -/
noncomputable def loop (proc : Nat → Nat → Bool) (fuel : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun W _ => Nat.beq W 0) (fun _ ih W acc => oo (Nat.beq W 0)
    ((fun W1 => (fun L => force (pos L) fun s => an (Nat.beq L (bit s)) (an (proc s acc) (ih W1 (Nat.xor acc L)))) (Nat.xor W W1)) (Nat.land W (Nat.sub W 1)))) fuel
/-- `A ++ B` -/
noncomputable def app (A B : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) B (fun t _ ih => t :: ih) A

/-! ### Tests for one set -/
/-- The elements of `rest` can be added one after the other to a set of size `k` and energy `e - 1` such that the energy stays at most 1; always the first possible element is added. -/
noncomputable def rer (fuel : Nat) : Nat → Nat → Nat → List Nat → List Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List Nat → List Nat → Bool) (fun _ _ _ _ _ => false)
    (fun _ ih g k e rest => List.rec (motive := fun _ => List Nat → Bool) (fun skipped => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) skipped)
      (fun r rs jh skipped => force (Nat.add (Nat.succ e) (dig g r)) fun x =>
        bif Nat.ble x (Nat.add k 2) then an (Nat.ble k x) (ih (Nat.add g (row r)) (Nat.succ k) (Nat.sub x k) (app skipped rs) []) else jh (r :: skipped)) rest) fuel
/-- the rows of `a` and `b`, lifted such that total costs of at least 3 are marked -/
noncomputable def two (a b : Nat) : Nat := Nat.add (Nat.add (row a) (row b)) (thr 2)
/-- all types have cost at least 3 with `a`, `b`, `s` together -/
noncomputable def good (a b s : Nat) : Bool := Nat.beq (Nat.land (Nat.add (two a b) (row s)) HI) HI
/-- the elements of `S` with cost 0 -/
noncomputable def zer (s : Nat) (S : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) [] (fun t _ ih => bif Nat.beq (dig (row s) t) 0 then t :: ih else ih) S
/-- `s`, `a` and an element of `Z` are a good triple -/
noncomputable def oneGood (s a : Nat) (Z : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun b _ ih => oo (an (Nat.beq (dig (row a) b) 0) (good a b s)) ih) Z
/-- `s` and two elements of `Z` are a good triple -/
noncomputable def anyGood (s : Nat) (Z : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun a Z' ih => oo (oneGood s a Z') ih) Z
/-- some element of `S` has cost at least `b` in the set with the sum of rows `g`; only elements with cost at least `d` with `s` are tested -/
noncomputable def anyDeg (g b s d : Nat) (S : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun t _ ih => oo (an (Nat.ble d (dig (row s) t)) (Nat.ble (Nat.add b (dig (row t) t)) (dig g t))) ih) S
/-- greatest cost of an element -/
noncomputable def mx (g : Nat) (S : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun t _ ih => force (Nat.sub (dig g t) (dig (row t) t)) fun c => bif Nat.ble ih c then c else ih) S
/-- removes the first element of cost `c` and continues with `ih` if the energy is not yet negative -/
noncomputable def greS (ih : Nat → Nat → Nat → List Nat → Bool) (g k e c : Nat) (S : List Nat) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun t ts jh skipped => bif Nat.beq (dig g t) (Nat.add c (dig (row t) t)) then oo (Nat.ble (Nat.add e k) (Nat.add c 2))
      (force (Nat.sub (Nat.add e k) (Nat.add c 2)) fun e' => ih (Nat.sub g (row t)) (Nat.sub k 1) e' (app skipped ts)) else jh (t :: skipped)) S
/-- removes an element of greatest cost again and again until the energy is negative -/
noncomputable def gre (fuel : Nat) : Nat → Nat → Nat → List Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List Nat → Bool) (fun _ _ _ _ => false) (fun _ ih g k e S => force (mx g S) fun c => greS ih g k e c S []) fuel
/-- marks of the types with cost at least 4 for some element -/
noncomputable def far (S : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun t _ ih => Nat.lor (big (row t) 3) ih) S
/-- no third type `c` for `a` and `b`; `x`: total cost of `b` and `c`, `B1`: marks of the types that are excluded by `S` or `a` -/
noncomputable def noTr2 (g B1 x b : Nat) : Bool :=
  force (Nat.sub x (dig g b)) fun y => Nat.beq (Nat.land (Nat.xor HI (Nat.lor B1 (Nat.lor (big (row b) 0) (big g y)))) (big g (Nat.sub y 1))) 0
/-- no second type for `a` with total cost at most half of what remains; `B`: marks of the types that are excluded by `S` -/
noncomputable def noTr1 (g j B a : Nat) : Bool :=
  force (Nat.sub (Nat.mul 3 j) (dig g a)) fun x => (fun B1 => loop (fun b _ => noTr2 g B1 x b) 4375 (Nat.xor HI (Nat.lor B1 (big g (Nat.div x 2)))) 0) (Nat.lor B (big (row a) 0))
/-- There is no triple with pairwise cost 0 and cost 3 with every element of `S`. The first type of a triple has total cost at most `j`, the size of `S`. -/
noncomputable def noTriple (S : List Nat) (g j : Nat) : Bool :=
  (fun B => loop (fun a _ => noTr1 g j B a) 4375 (Nat.xor HI (Nat.lor B (big g j))) 0) (far S)
/-- sum of the elements, to compare sets quickly -/
noncomputable def sum (L : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun t _ ih => Nat.add t ih) L
/-- `S` is, up to the order, one of the sets in the list -/
noncomputable def isLeaf (LV : List (Nat × List Nat)) (S : List Nat) : Bool :=
  force (sum S) fun x => List.rec (motive := fun _ => Bool) false (fun P _ ih => oo (an (Nat.beq P.1 x) (S.isPerm P.2)) ih) LV

/-! ### First search

The step from `S` to `s :: S` is successful in the following cases, which are tested in this order.

1. The type `s` was already treated as first element, and `s :: S` can also be built up starting with `s` (`child`).
2. The energy is 1 and nothing can be added (`step4`).
3. The new set contains a good triple (`step4`).
4. Without one of its elements the new set has negative energy (`step4`).
5. The energy is -1 and the new set is in the list `LV` (`step5`).
6. The energy is 0, the new set has at least 10 elements, and some subset has negative energy (`step6`).
7. The energy is 1, or it is 0 and the test `zero` is successful, and all further steps are successful (`step6`).
-/
/-- test for a set of size `j + 1` with energy 0: at most 9 elements, and no triple with cost 3 for all elements if the size is not divisible by 3 -/
noncomputable def zero (j : Nat) (S : List Nat) (g' : Nat) : Bool := an (Nat.ble 2 j) (an (Nat.ble j 8) (oo (Nat.beq (Nat.mod j 3) 2) (noTriple S g' (Nat.succ j))))
/-- type of the recursive function: set, sum of rows, size, energy plus 1, types to be added, types not yet treated -/
abbrev Rec : Type := List Nat → Nat → Nat → Nat → Nat → Nat → Bool
/-- cases 6 and 7 -/
noncomputable def step6 (ih : Rec) (j e' g' W : Nat) (S' : List Nat) (acc' : Nat) : Bool :=
  oo (an (Nat.beq e' 1) (an (Nat.ble 9 j) (gre 20 g' (Nat.succ j) 1 S'))) (an (oo (Nat.beq e' 2) (zero j S' g')) (ih S' g' (Nat.succ j) e' W acc'))
/-- cases 5 to 7 -/
noncomputable def step5 (LV : List (Nat × List Nat)) (ih : Rec) (j e' g' W : Nat) (S' : List Nat) (acc' : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (step6 ih j e' g' W S' acc') (isLeaf LV S') (Nat.beq e' 0)
/-- cases 2 to 7; `W`: types that can be added next -/
noncomputable def step4 (LV : List (Nat × List Nat)) (ih : Rec) (S : List Nat) (j e s acc e' g' M W : Nat) : Bool :=
  oo (an (Nat.beq W 0) (Nat.beq e' 2)) (oo (anyGood s (zer s S)) (oo (an (Nat.ble 4 j) (anyDeg g' (Nat.sub (Nat.add e' j) 1) s (Nat.sub (Nat.add e' 2) e) S))
    (step5 LV ih j e' g' W (s :: S) (Nat.lor acc M))))
/-- `M`: marks of the types that cannot be added to the new set -/
noncomputable def step3 (LV : List (Nat × List Nat)) (ih : Rec) (S : List Nat) (j e s acc e' g' M : Nat) : Bool :=
  step4 LV ih S j e s acc e' g' M (Nat.xor acc (Nat.land acc M))
/-- the new set has energy `e' - 1` and the sum of rows `g'` -/
noncomputable def step2 (LV : List (Nat × List Nat)) (ih : Rec) (S : List Nat) (j e s acc e' g' : Nat) : Bool :=
  step3 LV ih S j e s acc e' g' (force (Nat.sub (Nat.add j 2) e') (big g'))
/-- the step from `S` to `s :: S`; `ph`: the type `s` was already treated as first element -/
noncomputable def child (LV : List (Nat × List Nat)) (ih : Rec) (ph : Bool) (S : List Nat) (g j e s acc : Nat) : Bool :=
  force (Nat.add (Nat.succ e) (dig g s)) fun x => an (Nat.ble j x) (oo (an ph (rer 20 (row s) 1 2 S []))
    (force (Nat.sub x j) fun e' => step2 LV ih S j e s acc e' (Nat.add g (row s))))
/-- `S` has size `j`, energy `e - 1` and the sum of rows `g`; `W`: types to be added, `acc`: marks of all types except those that were already treated here -/
noncomputable def dfs1 (LV : List (Nat × List Nat)) (F0 : Nat) (fuel : Nat) : Rec :=
  Nat.rec (motive := fun _ => Rec) (fun _ _ _ _ _ _ => false)
    (fun _ ih S g j e W acc => (fun W0 => an (loop (fun s acc => child LV ih true S g j e s acc) 4375 W0 acc) (loop (fun s acc => child LV ih false S g j e s acc) 4375 (Nat.xor W W0) (Nat.xor acc W0)))
      (Nat.land W F0)) fuel
/-- marks of the types with rank less than `r` -/
def lower (r : Nat) : Nat := Nat.land (Nat.sub (Nat.mul (Nat.add 255 r) ONES) RK) HI
/-- the marks of `W` with index less than `n` -/
def below (W n : Nat) : Nat := Nat.land W (Nat.sub (Nat.pow 2 (Nat.mul 9 n)) 1)
/-- the first element is `x`, the second one is marked in `W` and lies in `[lo, hi)` -/
noncomputable def part1' (LV : List (Nat × List Nat)) (F0 x lo hi acc W : Nat) : Bool :=
  loop (fun s acc => child LV (dfs1 LV F0 11) false [x] (row x) 1 2 s acc) 4375 (Nat.xor (below W hi) (below W lo)) (Nat.xor acc (below W lo))
/-- all sets with the first element `x` of rank `r` and a second element in `[lo, hi)`; second elements with smaller rank are not needed -/
noncomputable def part1 (LV : List (Nat × List Nat)) (r x lo hi : Nat) : Bool :=
  (fun F0 M => (fun acc => part1' LV F0 x lo hi acc (Nat.xor acc M)) (Nat.xor HI (Nat.land F0 (Nat.xor HI M)))) (lower r) (big (row x) 0)

/-! ### Second search -/
/-- the new element `s` with cost `d` has the greatest cost among the new elements, for equal costs the greatest index -/
noncomputable def top (g s d : Nat) (R : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun t _ ih => an (Nat.ble (Nat.add (dig g t) (dig (row s) t)) (Nat.add (dig (row t) t) (bif Nat.ble t s then d else Nat.sub d 1))) ih) R
/-- type of the recursive function: new elements, sum of rows, size, energy plus 1, types to be added -/
abbrev Rec2 : Type := List Nat → Nat → Nat → Nat → Nat → Bool
/-- the recursive call for `s :: R`; the next element has at least the cost `d` of `s` -/
noncomputable def new2 (ih : Rec2) (R : List Nat) (j s d e' g' : Nat) : Bool :=
  an (Nat.beq (Nat.land g' HI) 0) (ih (s :: R) g' (Nat.succ j) e' (Nat.land (big g' (Nat.sub d 1)) (Nat.xor HI (big g' (Nat.sub (Nat.add j 2) e')))))
/-- the step from `R` to `s :: R` -/
noncomputable def child2 (ih : Rec2) (R : List Nat) (g j e s : Nat) : Bool :=
  force (dig g s) fun d => oo (Bool.not (top g s d R)) (force (Nat.add (Nat.succ e) d) fun x => an (Nat.ble j x) (an (Nat.ble 1 d) (force (Nat.sub x j) fun e' => new2 ih R j s d e' (Nat.add g (row s)))))
/-- `R`: new elements; the whole set has size `j`, energy `e - 1` and the sum of rows `g`; `W`: types to be added -/
noncomputable def dfs2 (fuel : Nat) : Rec2 :=
  Nat.rec (motive := fun _ => Rec2) (fun _ _ _ _ _ => false)
    (fun _ ih R g j e W => an (Nat.ble (lo j) e) (loop (fun s _ => child2 ih R g j e s) 4375 W 0)) fuel
/-- the sum of the rows of all elements -/
noncomputable def rows (S : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun t _ ih => Nat.add ih (row t)) S
/-- the length, for the kernel -/
noncomputable def len (S : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) S
/-- the second search for a set of size `k` with energy -1 and the sum of rows `g` -/
noncomputable def start2' (k g : Nat) : Bool := dfs2 20 [] g k 0 (Nat.xor HI (big g (Nat.succ k)))
/-- all sets that contain `P`, a set with energy -1 -/
noncomputable def start2 (P : List Nat) : Bool := force (len P) fun k => an (Nat.ble k 6) (start2' k (rows P))
/-- the second search for `n` sets of the list, starting with the index `a` -/
noncomputable def range2 (LV : List (Nat × List Nat)) (a n : Nat) : Bool := ((LV.drop a).take n).all fun P => start2 P.2
end BookCrossing.K6.Exact
