import BookCrossing.Flag.Data
import BookCrossing.Num.Pack
import BookCrossing.Sums
/-! The functions of the general lower bound: cyclic order, flags, and the three kinds of terms.
A flag consists of some named vertices (the roots) and one or two further vertices. Its values depend on the gaps between the roots that contain the further vertices
and on the pages of the edges at the further vertices. The pages are named in the order in which they occur at the roots. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

/-- `x, y, z` are different and lie in this cyclic order -/
def cyc (x y z : Nat) : Bool := (Nat.blt x y && Nat.blt y z) || (Nat.blt y z && Nat.blt z x) || (Nat.blt z x && Nat.blt x y)
/-- the same for a given direction around the circle -/
def cy (o : Bool) (x y z : Nat) : Bool := bif o then cyc z y x else cyc x y z

/-- entry of a list, or a default value -/
def gl {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: l, g + 1 => gl d l g
def ent : List Nat → Nat → Nat := gl 0

/-- renaming of the pages: `p` becomes 0, `q` becomes 1 -/
def rn (p q y : Nat) : Nat := bif Nat.beq y p then 0 else bif Nat.beq y q then 1 else 2
/-- first page in the list that differs from `p`; if there is none, one of the two other pages, chosen by `s = 1` or `s = 2` -/
def sd (s p : Nat) : List Nat → Nat
  | [] => Nat.mod (Nat.add p s) 3
  | c :: L => bif Nat.beq c p then sd s p L else c
/-- names of the pages if the roots have the pages `p, L` -/
def ren (s p : Nat) (L : List Nat) : Nat → Nat := rn p (sd s p L)
/-- all pages in the list are equal to `p` -/
def eqp (p : Nat) : List Nat → Bool
  | [] => true
  | c :: L => Nat.beq c p && eqp p L

/-- number with the digits `a, b, c` in base 3 -/
def n3 (a b c : Nat) : Nat := Nat.add (Nat.add (Nat.mul 9 a) (Nat.mul 3 b)) c
/-- the table for the names of the pages at the roots; the first one is always 0 -/
def tb6 (T : List (List (List (List Nat)))) (a b c d e : Nat) : List (List Nat) := gl [] (gl [] T (n3 0 a b)) (n3 c d e)
def tb4 (T : List (List (List Nat))) (a b c : Nat) : List (List Nat) := gl [] T (n3 a b c)
def tb2 (T : List (List (List Nat))) (a : Nat) : List (List Nat) := gl [] T a
def sel (z : Bool) (T : List (List Nat)) : List (List Nat) := bif z then T else []

def dig (X k : Nat) : Nat := Nat.mod (Nat.shiftRight X (Nat.mul 16 k)) 65536
/-- value of the packed function `X` for the pages `a, b, c` -/
def v3 (p : Nat → Nat) (X a b c : Nat) : Int := (dig X (n3 (p a) (p b) (p c)) : Int) - 32768
def v4 (p : Nat → Nat) (X a b c d : Nat) : Int := (dig X (Nat.add (Nat.mul 27 (p a)) (n3 (p b) (p c) (p d))) : Int) - 32768
/-- sums of products over the rows of a table -/
def sq3 (T : List (List Nat)) (p : Nat → Nat) (g a b c g' a' b' c' : Nat) : Int := lsum (fun R => v3 p (ent R g) a b c * v3 p (ent R g') a' b' c') T
def sq4 (T : List (List Nat)) (p : Nat → Nat) (g a b c d g' a' b' c' d' : Nat) : Int := lsum (fun R => v4 p (ent R g) a b c d * v4 p (ent R g') a' b' c' d') T

/-- five points in this cyclic order -/
def srt (o : Bool) (r0 r1 r2 r3 r4 : Nat) : Bool := cy o r0 r1 r2 && (cy o r0 r2 r3 && cy o r0 r3 r4)
/-- gap between five points that contains `z` -/
def gap5 (o : Bool) (r0 r1 r2 r3 r4 z : Nat) : Nat :=
  bif cy o r0 z r1 then 0 else bif cy o r1 z r2 then 1 else bif cy o r2 z r3 then 2 else bif cy o r3 z r4 then 3 else 4
/-- gap between three points that contains `z` -/
def gap3 (o : Bool) (r0 r1 r2 z : Nat) : Nat := bif cy o r0 z r1 then 0 else bif cy o r1 z r2 then 1 else 2
/-- number for the gaps `g, h` of two vertices; `b` tells which one comes first if they are in the same gap -/
def gg (g h : Nat) (b : Bool) : Nat :=
  bif Nat.beq g h then Nat.add (Nat.mul 2 g) (bif b then 0 else 1) else Nat.add 6 (Nat.add (Nat.mul 2 g) (bif Nat.beq h (Nat.mod (Nat.add g 1) 3) then 0 else 1))
/-- the point in front of the gap that contains `z` -/
def pre3 (o : Bool) (r0 r1 r2 z : Nat) : Nat := bif cy o r0 z r1 then r0 else bif cy o r1 z r2 then r1 else r2
def gap33 (o : Bool) (r0 r1 r2 a b : Nat) : Nat := gg (gap3 o r0 r1 r2 a) (gap3 o r0 r1 r2 b) (cy o (pre3 o r0 r1 r2 a) a b)

/-- term with the five roots `r0, …, r4`, three of them in one part and two in the other one; `c0, …, c5` are the pages of the edges between them -/
def t1 (T : List (List (List (List Nat)))) (o : Bool) (r0 r1 r2 r3 r4 c0 c1 c2 c3 c4 c5 z a b c z' a' b' c' : Nat) : Int :=
  bif srt o r0 r1 r2 r3 r4 then
    sq3 (tb6 T (ren 1 c0 [c1, c2, c3, c4, c5] c1) (ren 1 c0 [c1, c2, c3, c4, c5] c2) (ren 1 c0 [c1, c2, c3, c4, c5] c3) (ren 1 c0 [c1, c2, c3, c4, c5] c4) (ren 1 c0 [c1, c2, c3, c4, c5] c5))
      (ren 1 c0 [c1, c2, c3, c4, c5]) (gap5 o r0 r1 r2 r3 r4 z) a b c (gap5 o r0 r1 r2 r3 r4 z') a' b' c'
    + sq3 (sel (eqp c0 [c1, c2, c3, c4, c5]) (tb6 T 0 0 0 0 0)) (ren 2 c0 []) (gap5 o r0 r1 r2 r3 r4 z) a b c (gap5 o r0 r1 r2 r3 r4 z') a' b' c'
  else 0
/-- term with one root in the first part and four roots in the second part -/
def t2 (T : List (List (List Nat))) (o : Bool) (r0 r1 r2 r3 r4 c0 c1 c2 c3 z a b c d z' a' b' c' d' : Nat) : Int :=
  bif srt o r0 r1 r2 r3 r4 then
    sq4 (tb4 T (ren 1 c0 [c1, c2, c3] c1) (ren 1 c0 [c1, c2, c3] c2) (ren 1 c0 [c1, c2, c3] c3))
      (ren 1 c0 [c1, c2, c3]) (gap5 o r0 r1 r2 r3 r4 z) a b c d (gap5 o r0 r1 r2 r3 r4 z') a' b' c' d'
    + sq4 (sel (eqp c0 [c1, c2, c3]) (tb4 T 0 0 0)) (ren 2 c0 []) (gap5 o r0 r1 r2 r3 r4 z) a b c d (gap5 o r0 r1 r2 r3 r4 z') a' b' c' d'
  else 0
/-- term with one root in the first part, two roots in the second part, and one further vertex in both parts -/
def t3 (T : List (List (List Nat))) (o : Bool) (r0 r1 r2 c0 c1 u z a b c d u' z' a' b' c' d' : Nat) : Int :=
  bif cy o r0 r1 r2 then
    sq4 (tb2 T (ren 1 c0 [c1] c1)) (ren 1 c0 [c1]) (gap33 o r0 r1 r2 u z) a b c d (gap33 o r0 r1 r2 u' z') a' b' c' d'
    + sq4 (sel (eqp c0 [c1]) (tb2 T 0)) (ren 2 c0 []) (gap33 o r0 r1 r2 u z) a b c d (gap33 o r0 r1 r2 u' z') a' b' c' d'
  else 0
/-- the chords `x y` and `u v` cross and lie on the same page -/
def t0 (x y u v c d : Nat) : Int := bif (cyc x u y != cyc x v y) && Nat.beq c d then 1 else 0
end BookCrossing.Flag
