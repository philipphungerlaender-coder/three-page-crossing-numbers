import BookCrossing.Full.Local
/-!
# The local inequality with additional terms

* Two wrong edges between opposite groups on the same page whose `b`-vertices are in different groups give an additional term 1.
* Two vertices of one group and two vertices of a neighbouring group give an additional term 1 if the page of the outer edge is different from the pages of the two other edges at its ends.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- both edges are wrong edges between opposite groups, on the same page and in different groups -/
def dbB (jv is f1 jw it f4 : Nat) : Bool :=
  dbS jv is f1 jw it f4 && (!Nat.beq jv jw && !dbX jv is f1 jw it f4)
/-- the outer edge has another page than the two edges -/
def slk (f0 f1 f4 : Nat) : Bool := !Nat.beq f0 f1 && !Nat.beq f0 f4
/-- no pair in the wrong order -/
def nov (iv1 iv2 iv3 iv4 : Bool) : Bool := (!iv1 && !iv2) && (!iv3 && !iv4)
/-- additional term for four vertices of the neighbouring groups `B_j`, `A_j` -/
def nR (j i i' : Nat) (iv1 iv2 iv3 iv4 lb la : Bool) (f0 f1 f4 : Nat) : Bool :=
  (Nat.beq i j && Nat.beq i' j) && (nov iv1 iv2 iv3 iv4 && ((lb && la) && slk f0 f1 f4))
/-- additional term for four vertices of the neighbouring groups `A_i`, `B_{i+1}` -/
def nL (j i i' : Nat) (iv1 iv2 iv3 iv4 lb la : Bool) (f0 f1 f4 : Nat) : Bool :=
  (Nat.beq j (pl i 1) && Nat.beq j (pl i' 1)) && (nov iv1 iv2 iv3 iv4 && ((lb && la) && slk f0 f1 f4))

/-- `ineqX` with the additional terms -/
def ineqN (sv sw ss st : Nat) (vw s_t vs vt ws wt : Bool) (f1 f2 f3 f4 : Nat) : Int :=
  let jv := Nat.mod (Nat.div sv 2) 3
  let jw := Nat.mod (Nat.div sw 2) 3
  let is := Nat.div ss 2
  let it := Nat.div st 2
  let lvw := lefB sv sw vw
  let lwv := lefB sw sv (!vw)
  let lst := lefA ss st s_t
  let lts := lefA st ss (!s_t)
  let ivs := invS sv ss vs
  let ivt := invS sv st vt
  let iws := invS sw ss ws
  let iwt := invS sw st wt
  wh (((vw == ws) != (vt != s_t)) && Nat.beq (pgS jv is f1) (pgS jw it f4)) 1 + wh (((vw == wt) != (vs == s_t)) && Nat.beq (pgS jv it f2) (pgS jw is f3)) 1
    + (wh lvw 1 + wh lwv 1) * (wh lst 1 + wh lts 1)
    - wh (lvw && Nat.beq (wB jv is f1 f3) (wB jv it f2 f4)) 1 - wh (lwv && Nat.beq (wB jw is f3 f1) (wB jw it f4 f2)) 1
    - wh (lst && Nat.beq (wA is jv f1 f2) (wA is jw f3 f4)) 1 - wh (lts && Nat.beq (wA it jv f2 f1) (wA it jw f4 f3)) 1
    - (psi jv jw is it lwv lvw lts lst f1 f4 f3 f2 ivs iwt iws ivt + psi jv jw it is lwv lvw lst lts f2 f3 f4 f1 ivt iws iwt ivs
      + psi jw jv is it lvw lwv lts lst f3 f2 f1 f4 iws ivt ivs iwt + psi jw jv it is lvw lwv lst lts f4 f1 f2 f3 iwt ivs ivt iws)
    + wh (dbX jv is f1 jw it f4) 2 + wh (dbX jv it f2 jw is f3) 2 - wh (dbB jv is f1 jw it f4) 1 - wh (dbB jv it f2 jw is f3) 1
    - (wh (nR jv is it ivs ivt iws iwt lvw lst f2 f1 f4) 1 + wh (nR jv it is ivt ivs iwt iws lvw lts f1 f2 f3) 1
      + wh (nR jw is it iws iwt ivs ivt lwv lst f4 f3 f2) 1 + wh (nR jw it is iwt iws ivt ivs lwv lts f3 f4 f1) 1)
    - (wh (nL jv is it ivs ivt iws iwt lvw lst f3 f1 f4) 1 + wh (nL jv it is ivt ivs iwt iws lvw lts f4 f2 f3) 1
      + wh (nL jw is it iws iwt ivs ivt lwv lst f1 f3 f2) 1 + wh (nL jw it is iwt iws ivt ivs lwv lts f2 f4 f1) 1)
/-- all cases with `v` in the section `sv` and `w` in the section `sw` -/
def okN (sv sw : Nat) : Bool :=
  [1, 3, 5].all fun ss => [1, 3, 5].all fun st => tf.all fun vw => tf.all fun s_t => tf.all fun vs => tf.all fun vt => tf.all fun ws => tf.all fun wt =>
    !okL sv sw ss st vw s_t vs vt ws wt || three.all fun f1 => three.all fun f2 => three.all fun f3 => three.all fun f4 => nonneg (ineqN sv sw ss st vw s_t vs vt ws wt f1 f2 f3 f4)
end BookCrossing.Stable
