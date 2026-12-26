import BookCrossing.Stable.Local
/-!
# The local inequality with a sharper term for two wrong edges

Two wrong edges between opposite groups only need the correction term 2 if their vertices are in different groups,
and not if one of them has `f = 2` with its vertex in `B_j` and the other one has `f = 1` with its vertex in `B_{j+2}`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- both edges are wrong edges between opposite groups, and the pair needs a correction term -/
def dbX (jv is f1 jw it f4 : Nat) : Bool :=
  dbS jv is f1 jw it f4 && (!Nat.beq jv jw && !((Nat.beq f1 2 && Nat.beq f4 1) && Nat.beq jw (pl jv 2)) && !((Nat.beq f1 1 && Nat.beq f4 2) && Nat.beq jv (pl jw 2)))

/-- `ineq` with the sharper correction term -/
def ineqX (sv sw ss st : Nat) (vw s_t vs vt ws wt : Bool) (f1 f2 f3 f4 : Nat) : Int :=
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
    + wh (dbX jv is f1 jw it f4) 2 + wh (dbX jv it f2 jw is f3) 2
/-- all cases with `v` in the section `sv` and `w` in the section `sw` -/
def okX (sv sw : Nat) : Bool :=
  [1, 3, 5].all fun ss => [1, 3, 5].all fun st => tf.all fun vw => tf.all fun s_t => tf.all fun vs => tf.all fun vt => tf.all fun ws => tf.all fun wt =>
    !okL sv sw ss st vw s_t vs vt ws wt || three.all fun f1 => three.all fun f2 => three.all fun f3 => three.all fun f4 => nonneg (ineqX sv sw ss st vw s_t vs vt ws wt f1 f2 f3 f4)
end BookCrossing.Stable
