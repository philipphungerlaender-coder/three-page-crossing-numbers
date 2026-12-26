import BookCrossing.Stable.Local
/-!
# The local inequality in a sharper form

Two terms are new compared with `Stable/Local.lean`:

* `kap`: The deduction for two wrong edges between opposite groups is only needed if they belong to different groups, and for one kind of pairs there is a crossing left.
* `s0`: For two neighbouring groups, a crossing is left if the edge between the two outer vertices has another page (relative to the normal one) than the two edges between an outer and an inner vertex.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- wrong edges of different type whose groups follow each other such that the edges cross -/
def good (jq fq jw fw : Nat) : Bool := (Nat.beq fq 2 && Nat.beq jw (pl jq 2) && Nat.beq fw 1) || (Nat.beq fq 1 && Nat.beq jw (pl jq 1) && Nat.beq fw 2)
/-- deduction for the edges `q p` and `w t` -/
def kap (jq ip fq jw it fw : Nat) : Int := wh (dbS jq ip fq jw it fw && !Nat.beq jq jw) 2 - wh (dbS jq ip fq jw it fw && good jq fq jw fw) 3
/-- `v` is left of `w` in the group `j`, and `s` is left of `t` in the group `i` -/
def s0 (j i fvs fvt fws fwt : Nat) : Int :=
  wh (Nat.beq i (pl j 2) && (!Nat.beq fws fvs && !Nat.beq fws fwt)) 1 + wh (Nat.beq i j && (!Nat.beq fvt fwt && !Nat.beq fvt fvs)) 1

/-- The sharper inequality says that this number is not negative. The arguments are the same as for `ineq`. -/
def ineq2 (sv sw ss st : Nat) (vw s_t vs vt ws wt : Bool) (f1 f2 f3 f4 : Nat) : Int :=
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
  let ni := !(ivs || ivt || iws || iwt)
  wh (((vw == ws) != (vt != s_t)) && Nat.beq (pgS jv is f1) (pgS jw it f4)) 1 + wh (((vw == wt) != (vs == s_t)) && Nat.beq (pgS jv it f2) (pgS jw is f3)) 1
    + (wh lvw 1 + wh lwv 1) * (wh lst 1 + wh lts 1)
    - wh (lvw && Nat.beq (wB jv is f1 f3) (wB jv it f2 f4)) 1 - wh (lwv && Nat.beq (wB jw is f3 f1) (wB jw it f4 f2)) 1
    - wh (lst && Nat.beq (wA is jv f1 f2) (wA is jw f3 f4)) 1 - wh (lts && Nat.beq (wA it jv f2 f1) (wA it jw f4 f3)) 1
    - (psi jv jw is it lwv lvw lts lst f1 f4 f3 f2 ivs iwt iws ivt + psi jv jw it is lwv lvw lst lts f2 f3 f4 f1 ivt iws iwt ivs
      + psi jw jv is it lvw lwv lts lst f3 f2 f1 f4 iws ivt ivs iwt + psi jw jv it is lvw lwv lst lts f4 f1 f2 f3 iwt ivs ivt iws)
    + kap jv is f1 jw it f4 + kap jv it f2 jw is f3
    - (wh (lvw && lst && ni) (s0 jv is f1 f2 f3 f4) + wh (lwv && lst && ni) (s0 jw is f3 f4 f1 f2) + wh (lvw && lts && ni) (s0 jv it f2 f1 f4 f3) + wh (lwv && lts && ni) (s0 jw it f4 f3 f2 f1))

/-- all cases with `v` in the section `sv` and `w` in the section `sw` -/
def okAll2 (sv sw : Nat) : Bool :=
  [1, 3, 5].all fun ss => [1, 3, 5].all fun st => tf.all fun vw => tf.all fun s_t => tf.all fun vs => tf.all fun vt => tf.all fun ws => tf.all fun wt =>
    !okL sv sw ss st vw s_t vs vt ws wt || three.all fun f1 => three.all fun f2 => three.all fun f3 => three.all fun f4 => nonneg (ineq2 sv sw ss st vw s_t vs vt ws wt f1 f2 f3 f4)
end BookCrossing.Stable
