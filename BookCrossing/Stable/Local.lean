import BookCrossing.Flag.Main
/-!
# The local inequality

An inequality for two vertices `v, w` of the second part and two vertices `s, t` of the first part of a drawing that is close to the normal drawing.
The vertices lie in seven sections of the line. Only the sections, the order of the four vertices and the pages of the four edges matter, so there are finitely many cases.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- `x` if `b` holds, otherwise 0 -/
def wh (b : Bool) (x : Int) : Int := bif b then x else 0
/-- 1 if `b` holds, otherwise 0 -/
def bi (b : Bool) : Int := wh b 1
/-- the group `j + d` -/
def pl (j d : Nat) : Nat := Nat.mod (Nat.add j d) 3

/-! Notation: `q, w` are vertices of the second part in the groups `jq, jw`, and `p, t` are vertices of the first part in the groups `ip, it`.
`lwq` means that `w` is left of `q` in the same group, and so on. `fqp` is the page of the edge `q p` minus its normal page. -/
/-- terms for an edge `q p` between opposite groups with `f = 2` -/
def psL (jq jw it : Nat) (lwq lqw ltp lpt : Bool) (fwt : Nat) : Int :=
  wh (Nat.beq jw (pl jq 1) && Nat.beq it (pl jq 2)) 1 - wh (lwq && ltp) 1 - wh (lqw && lpt) 1 + wh (lwq && Nat.beq it jw) 1 - wh (lwq && Nat.beq it jw && !Nat.beq fwt 0) 2
    + wh (ltp && Nat.beq jw (pl it 1)) 1 - wh (ltp && Nat.beq jw (pl it 1) && !Nat.beq fwt 0) 2 - wh (lqw && Nat.beq it (pl jw 2) && Nat.beq fwt 2) 1 - wh (lpt && Nat.beq jw it && Nat.beq fwt 2) 1
/-- terms for an edge `q p` between opposite groups with `f = 1` -/
def psR (jq jw it : Nat) (lwq lqw ltp lpt : Bool) (fwt : Nat) : Int :=
  wh (Nat.beq jw (pl jq 2) && Nat.beq it jq) 1 - wh (lwq && ltp) 1 - wh (lqw && lpt) 1 + wh (lqw && Nat.beq it (pl jw 2)) 1 - wh (lqw && Nat.beq it (pl jw 2) && !Nat.beq fwt 0) 2
    + wh (lpt && Nat.beq jw it) 1 - wh (lpt && Nat.beq jw it && !Nat.beq fwt 0) 2 - wh (lwq && Nat.beq it jw && Nat.beq fwt 1) 1 - wh (ltp && Nat.beq jw (pl it 1) && Nat.beq fwt 1) 1
/-- terms for `q` and `p` in the wrong order, without disturbances -/
def psV (jq jw ip it fwp fqt : Nat) : Int :=
  wh (Nat.beq jw jq && Nat.beq it ip) 1 - wh ((Nat.beq jw jq && Nat.beq fwp 0) && Nat.beq it ip) 1 - wh (Nat.beq jw jq && (Nat.beq it ip && Nat.beq fqt 0)) 1
    + wh (Nat.beq jw (pl jq 1) && Nat.beq it (pl ip 1)) 1 + wh (Nat.beq jw (pl jq 2) && Nat.beq it (pl ip 2)) 1
    - wh ((Nat.beq jw jq && Nat.beq fwp 1) && Nat.beq it (pl ip 1)) 1 - wh ((Nat.beq jw jq && Nat.beq fwp 2) && Nat.beq it (pl ip 2)) 1
    - wh (Nat.beq jw (pl jq 1) && (Nat.beq it ip && Nat.beq fqt 1)) 1 - wh (Nat.beq jw (pl jq 2) && (Nat.beq it ip && Nat.beq fqt 2)) 1
/-- disturbances -/
def psD (jq jw ip it fwt fwp fqt : Nat) (iwt iwp iqt : Bool) : Int :=
  wh (!Nat.beq fwt 0) 2 + wh iwt 2 + wh (!Nat.beq it ip && !Nat.beq fqt 0) 2 + wh (!Nat.beq jw jq && !Nat.beq fwp 0) 2 + wh iwp 2 + wh iqt 2
def psi (jq jw ip it : Nat) (lwq lqw ltp lpt : Bool) (fqp fwt fwp fqt : Nat) (iqp iwt iwp iqt : Bool) : Int :=
  wh (Nat.beq ip (pl jq 1) && Nat.beq fqp 2) (psL jq jw it lwq lqw ltp lpt fwt) + wh (Nat.beq ip (pl jq 1) && Nat.beq fqp 1) (psR jq jw it lwq lqw ltp lpt fwt)
    + wh iqp (psV jq jw ip it fwp fqt - psD jq jw ip it fwt fwp fqt iwt iwp iqt)

/-- the letter of `s` in the word of the pair `v, w`, where `v` is left of `w` in the group `j` -/
def wB (j i fv fw : Nat) : Nat := pl (Nat.add i (Nat.mul 2 j)) (bif Nat.beq i j then fv else bif Nat.beq i (pl j 1) then 0 else fw)
/-- the letter of `v` in the word of the pair `s, t`, where `s` is left of `t` in the group `i` -/
def wA (i j fs ft : Nat) : Nat := pl (Nat.add j (Nat.mul 2 i)) (bif Nat.beq j i then ft else bif Nat.beq j (pl i 1) then fs else 0)

/-- sections: `x` is left of `y` in the same group of the second part, if `lxy` tells whether its position is smaller -/
def lefB (sx sy : Nat) (lxy : Bool) : Bool := (Nat.beq sx sy && lxy) || (Nat.beq sx 6 && Nat.beq sy 0)
def lefA (sx sy : Nat) (lxy : Bool) : Bool := Nat.beq sx sy && lxy
/-- wrong order; `lvs` tells whether `v` is left of `s` on the line -/
def invS (sv ss : Nat) (lvs : Bool) : Bool := (Nat.beq ss (Nat.add sv 1) && !lvs) || (Nat.beq sv (Nat.add ss 1) && lvs)
def pgS (j i f : Nat) : Nat := pl (Nat.add j i) f
/-- both edges are wrong edges between opposite groups -/
def dbS (jv is f1 jw it f4 : Nat) : Bool := (Nat.beq is (pl jv 1) && !Nat.beq f1 0) && (Nat.beq it (pl jw 1) && !Nat.beq f4 0)

/-- The local inequality says that this number is not negative. The arguments `vw, st, vs, vt, ws, wt` tell which of two vertices has the smaller position;
`f1, f2, f3, f4` belong to the edges `v s`, `v t`, `w s`, `w t`. -/
def ineq (sv sw ss st : Nat) (vw s_t vs vt ws wt : Bool) (f1 f2 f3 f4 : Nat) : Int :=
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
    + wh (dbS jv is f1 jw it f4) 2 + wh (dbS jv it f2 jw is f3) 2

/-- sections with a distance of at least 2 are in the right order; `lxy` tells whether `x` is left of `y` -/
def okO (sx sy : Nat) (lxy : Bool) : Bool := (!Nat.ble (Nat.add sx 2) sy || lxy) && (!Nat.ble (Nat.add sy 2) sx || !lxy)
/-- no cycle -/
def okT (xy yz xz : Bool) : Bool := !((xy && yz && !xz) || (!xy && !yz && xz))
def okL (sv sw ss st : Nat) (vw s_t vs vt ws wt : Bool) : Bool :=
  (okO sv sw vw && okO ss st s_t) && ((okO sv ss vs && okO sv st vt) && (okO sw ss ws && okO sw st wt)) && ((okT vw ws vs && okT vw wt vt) && (okT vs s_t vt && okT ws s_t wt))
def nonneg : Int → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false
def tf : List Bool := [false, true]
/-- all cases with `v` in the section `sv` and `w` in the section `sw` -/
def okAll (sv sw : Nat) : Bool :=
  [1, 3, 5].all fun ss => [1, 3, 5].all fun st => tf.all fun vw => tf.all fun s_t => tf.all fun vs => tf.all fun vt => tf.all fun ws => tf.all fun wt =>
    !okL sv sw ss st vw s_t vs vt ws wt || three.all fun f1 => three.all fun f2 => three.all fun f3 => three.all fun f4 => nonneg (ineq sv sw ss st vw s_t vs vt ws wt f1 f2 f3 f4)
end BookCrossing.Stable
