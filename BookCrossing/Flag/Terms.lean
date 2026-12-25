import BookCrossing.Flag.Data
import BookCrossing.Num.Pack
import BookCrossing.Sums
/-! The functions of the general lower bound: cyclic order, flags, and the three kinds of terms. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

/-- `x, y, z` are different and lie in this cyclic order -/
def cyc (x y z : Nat) : Bool := (Nat.blt x y && Nat.blt y z) || (Nat.blt y z && Nat.blt z x) || (Nat.blt z x && Nat.blt x y)

/-- renaming of the pages: first page seen at the roots becomes 0, the next one 1 -/
def prm (x0 x1 x2 y : Nat) : Nat :=
  bif Nat.beq y x0 then 0 else
  bif Nat.beq x1 x0 then (bif Nat.beq x2 x0 then (bif Nat.blt y (3 - x0 - y) then 1 else 2) else (bif Nat.beq y x2 then 1 else 2))
  else (bif Nat.beq y x1 then 1 else 2)
/-- table that belongs to the pattern of the root pages -/
def tb (x0 x1 x2 : Nat) : List (List Nat) :=
  bif Nat.beq x1 x0 then (bif Nat.beq x2 x0 then tab1_0 else tab1_1) else (bif Nat.beq x2 x0 then tab1_2 else bif Nat.beq x2 x1 then tab1_3 else tab1_4)
def dig (X k : Nat) : Nat := Nat.mod (Nat.shiftRight X (Nat.mul 16 k)) 65536
def ent : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, g + 1 => ent l g
/-- value of the packed function `X` at the pages `a, b, c` -/
def vl (p : Nat → Nat) (X a b c : Nat) : Int := (dig X (Nat.add (Nat.add (Nat.mul 9 (p a)) (Nat.mul 3 (p b))) (p c)) : Int) - 16384

/-- arc of the circle that contains `z`: between `x0, x1`, between `x1, x2`, between `x2, y`, or between `y, x0` -/
def gap1 (x0 x1 x2 y z : Nat) : Nat := bif cyc x0 z x1 then 0 else bif cyc x1 z x2 then 1 else bif cyc x2 z y then 2 else 3
/-- position of `a, b` relative to the roots `x, y` -/
def gap3 (x y a b : Nat) : Nat :=
  bif cyc x a y then (bif cyc x b y then (bif cyc x a b then 0 else 1) else 2) else (bif cyc x b y then 3 else (bif cyc y a b then 4 else 5))

/-- term with roots `x0, x1, x2` in one class and `y` in the other one -/
def t1 (x0 x1 x2 y c0 c1 c2 z a b c z' a' b' c' : Nat) : Int :=
  bif cyc x0 x1 x2 && cyc x2 y x0 then
    lsum (fun R => vl (prm c0 c1 c2) (ent R (gap1 x0 x1 x2 y z)) a b c * vl (prm c0 c1 c2) (ent R (gap1 x0 x1 x2 y z')) a' b' c') (tb c0 c1 c2)
  else 0
/-- term with roots `x` and `y` -/
def t3 (x y t a b u v w a' b' u' v' w' : Nat) : Int :=
  lsum (fun R => vl (prm t t t) (ent R (gap3 x y a b)) u v w * vl (prm t t t) (ent R (gap3 x y a' b')) u' v' w') tab3
/-- the chords `x y` and `u v` cross and lie on the same page -/
def t0 (x y u v c d : Nat) : Int := bif (cyc x u y != cyc x v y) && Nat.beq c d then 1 else 0
end BookCrossing.Flag
