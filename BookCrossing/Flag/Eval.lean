import BookCrossing.Flag.Terms
import BookCrossing.Flag.PackZ
/-! Numbers whose digits are the values of the terms for all choices of the pages of the edges `0, …, 5`; the pages of the edges 6, 7, 8 are fixed.
These definitions are evaluated by the kernel; they only use operations on natural numbers that the kernel does in one step. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

/-- continue with the number `n ≤ 2` in evaluated form; then equal subterms are recognized by the kernel and evaluated only once -/
def frc (n : Nat) (k : Nat → Nat) : Nat :=
  match n with
  | 0 => k 0
  | 1 => k 1
  | _ => k 2
def sp (e : Nat) : Nat := Nat.mul 48 (Nat.pow 3 e)
/-- `x + W * (y + W * z)` -/
def jn (e x y z : Nat) : Nat := Nat.add x (Nat.shiftLeft (Nat.add y (Nat.shiftLeft z (sp e))) (sp e))
def stN (e c : Nat) (g : Nat → Nat) : Nat := bif Nat.blt e 6 then jn e (g 0) (g 1) (g 2) else g c
noncomputable def nsum (F : List Nat → Nat) (L : List (List Nat)) : Nat := List.rec (motive := fun _ => Nat) 0 (fun R _ ih => Nat.add (F R) ih) L
def one3 (e0 e1 e2 : Nat) : Nat := stN e0 0 fun _ => stN e1 0 fun _ => stN e2 0 fun _ => 1
/-- the entries of `X` for all pages of the variables `e0, e1, e2`; `s0, s1, s2` are 16 times their place values, `a0, a1, a2` are their values if they are fixed -/
def ev3 (p : Nat → Nat) (X e0 s0 a0 e1 s1 a1 e2 s2 a2 : Nat) : Nat :=
  stN e0 a0 fun x => stN e1 a1 fun y => stN e2 a2 fun z =>
    Nat.mod (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight X (Nat.mul s0 (p x))) (Nat.mul s1 (p y))) (Nat.mul s2 (p z))) 65536
/-- the variables are sorted, the one with the largest number comes first -/
def pv (p : Nat → Nat) (X e0 e1 e2 a0 a1 a2 : Nat) : Nat :=
  bif Nat.blt e0 e1 then (bif Nat.blt e1 e2 then ev3 p X e2 16 a2 e1 48 a1 e0 144 a0 else bif Nat.blt e0 e2 then ev3 p X e1 48 a1 e2 16 a2 e0 144 a0 else ev3 p X e1 48 a1 e0 144 a0 e2 16 a2)
  else (bif Nat.blt e0 e2 then ev3 p X e2 16 a2 e0 144 a0 e1 48 a1 else bif Nat.blt e1 e2 then ev3 p X e0 144 a0 e2 16 a2 e1 48 a1 else ev3 p X e0 144 a0 e1 48 a1 e2 16 a2)

/-- `fA - fB` is the sum of the products of the values `u` over the table, where the table contains `u + 2 ^ 14` -/
noncomputable def fA (T : List (List Nat)) (p : Nat → Nat) (g g' e3 e4 e5 e6 e7 e8 a3 a4 a5 a6 a7 a8 : Nat) : Nat :=
  Nat.add (nsum (fun R => Nat.mul (pv p (ent R g) e3 e4 e5 a3 a4 a5) (pv p (ent R g') e6 e7 e8 a6 a7 a8)) T)
    (Nat.mul (Nat.mul (nsum (fun _ => 1) T) 268435456) (Nat.mul (one3 e3 e4 e5) (one3 e6 e7 e8)))
noncomputable def fB (T : List (List Nat)) (p : Nat → Nat) (g g' e3 e4 e5 e6 e7 e8 a3 a4 a5 a6 a7 a8 : Nat) : Nat :=
  Nat.mul 16384 (Nat.add (Nat.mul (nsum (fun R => pv p (ent R g) e3 e4 e5 a3 a4 a5) T) (one3 e6 e7 e8)) (Nat.mul (one3 e3 e4 e5) (nsum (fun R => pv p (ent R g') e6 e7 e8 a6 a7 a8) T)))
def fr6 (v : Nat → Nat) (e3 e4 e5 e6 e7 e8 : Nat) (k : Nat → Nat → Nat → Nat → Nat → Nat → Nat) : Nat :=
  frc (v e3) fun a3 => frc (v e4) fun a4 => frc (v e5) fun a5 => frc (v e6) fun a6 => frc (v e7) fun a7 => frc (v e8) fun a8 => k a3 a4 a5 a6 a7 a8

/-- type of `fA` and `fB` -/
abbrev Fun := List (List Nat) → (Nat → Nat) → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
/-- terms with three roots in one part; `v` contains the values of the fixed variables -/
def M1 (F : Fun) (x0 x1 x2 y z z' : Nat) (e0 e1 e2 e3 e4 e5 e6 e7 e8 : Nat) (v : Nat → Nat) : Nat :=
  bif cyc x0 x1 x2 && cyc x2 y x0 then
    frc (v e0) fun a0 => frc (v e1) fun a1 => frc (v e2) fun a2 => fr6 v e3 e4 e5 e6 e7 e8 fun a3 a4 a5 a6 a7 a8 =>
      stN e0 a0 fun c0 => stN e1 a1 fun c1 => stN e2 a2 fun c2 => F (tb c0 c1 c2) (prm c0 c1 c2) (gap1 x0 x1 x2 y z) (gap1 x0 x1 x2 y z') e3 e4 e5 e6 e7 e8 a3 a4 a5 a6 a7 a8
  else 0
/-- terms with one root in both parts -/
def M3 (F : Fun) (x y a b a' b' : Nat) (e0 e1 e2 e3 e4 e5 e6 e7 e8 : Nat) (v : Nat → Nat) : Nat :=
  frc (v e0) fun a0 => fr6 v e3 e4 e5 e6 e7 e8 fun a3 a4 a5 a6 a7 a8 =>
    stN e2 0 fun _ => stN e1 0 fun _ => stN e0 a0 fun t => F tab3 (prm t t t) (gap3 x y a b) (gap3 x y a' b') e3 e4 e5 e6 e7 e8 a3 a4 a5 a6 a7 a8
/-- `x` times `1 + W + W ^ 2` for all free variables in the list -/
def oneL : List Nat → Nat → Nat
  | [], x => x
  | e :: L, x => stN e 0 fun _ => oneL L x
/-- the variables `e` and `e'` have the same value -/
def M0 (x y u w e e' : Nat) (v : Nat → Nat) : Nat :=
  bif cyc x u y != cyc x w y then
    frc (v e) fun a => frc (v e') fun a' => oneL ((down 9).filter fun i => !(Nat.beq i e || Nat.beq i e')) (stN e a fun c => stN e' a' fun d => bif Nat.beq c d then 1 else 0)
  else 0
end BookCrossing.Flag
