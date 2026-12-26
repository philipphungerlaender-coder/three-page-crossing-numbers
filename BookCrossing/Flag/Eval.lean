import BookCrossing.Flag.Terms
import BookCrossing.Flag.Sched
/-! Numbers whose digits are the values of the terms for all choices of the pages of the edges `0, …, 7`; the pages of the edges `8, …, 11` are fixed.
These definitions are evaluated by the kernel; they only use operations on natural numbers that the kernel does in one step. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

/-- continue with the number `n ≤ 2` in evaluated form; then equal subterms are recognized by the kernel and evaluated only once -/
def frc (n : Nat) (k : Nat → Nat) : Nat :=
  match n with
  | 0 => k 0
  | 1 => k 1
  | _ => k 2
def stN (e c : Nat) (g : Nat → Nat) : Nat := bif Nat.blt e 8 then jo (sp e) (g 0) (g 1) (g 2) else g c
/-- entry of a list, for the evaluation in the kernel -/
noncomputable def ix {α : Type} (d : α) (l : List α) : Nat → α :=
  List.rec (motive := fun _ => Nat → α) (fun _ => d) (fun a _ ih g => Nat.rec (motive := fun _ => α) a (fun g' _ => ih g') g) l

/-! ## Products of the rows of a table -/
def nsum (F : List Nat → Nat) : List (List Nat) → Nat
  | [] => 0
  | R :: L => Nat.add (F R) (nsum F L)
def one3 (e0 e1 e2 : Nat) : Nat := stN e0 0 fun _ => stN e1 0 fun _ => stN e2 0 fun _ => 1
def one4 (e0 e1 e2 e3 : Nat) : Nat := stN e0 0 fun _ => one3 e1 e2 e3
/-- the entries of `X` for all pages of the variables `e0, e1, e2`; `a0, a1, a2` are their values if they are fixed -/
def pv3 (p : Nat → Nat) (X e0 e1 e2 a0 a1 a2 : Nat) : Nat := stN e0 a0 fun x => stN e1 a1 fun y => stN e2 a2 fun z => dig X (n3 (p x) (p y) (p z))
def pv4 (p : Nat → Nat) (X e0 e1 e2 e3 a0 a1 a2 a3 : Nat) : Nat :=
  stN e0 a0 fun x => stN e1 a1 fun y => stN e2 a2 fun z => stN e3 a3 fun w => dig X (Nat.add (Nat.mul 27 (p x)) (n3 (p y) (p z) (p w)))

/-- type of the functions `fA` and `fB` below: table, names of the pages, two gaps, edges and values -/
abbrev Fun3 := List (List Nat) → (Nat → Nat) → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
abbrev Fun4 := List (List Nat) → (Nat → Nat) → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
/-- `fA3 - fB3` is the sum of the products of the values `u` over the table, where the table contains `u + 2 ^ 15` -/
def fA3 : Fun3 := fun T p g g' e0 e1 e2 e3 e4 e5 a0 a1 a2 a3 a4 a5 =>
  Nat.add (nsum (fun R => Nat.mul (pv3 p (ent R g) e0 e1 e2 a0 a1 a2) (pv3 p (ent R g') e3 e4 e5 a3 a4 a5)) T)
    (Nat.mul (Nat.mul (nsum (fun _ => 1) T) 1073741824) (Nat.mul (one3 e0 e1 e2) (one3 e3 e4 e5)))
def fB3 : Fun3 := fun T p g g' e0 e1 e2 e3 e4 e5 a0 a1 a2 a3 a4 a5 =>
  Nat.mul 32768 (Nat.add (Nat.mul (nsum (fun R => pv3 p (ent R g) e0 e1 e2 a0 a1 a2) T) (one3 e3 e4 e5)) (Nat.mul (one3 e0 e1 e2) (nsum (fun R => pv3 p (ent R g') e3 e4 e5 a3 a4 a5) T)))
def fA4 : Fun4 := fun T p g g' e0 e1 e2 e3 e4 e5 e6 e7 a0 a1 a2 a3 a4 a5 a6 a7 =>
  Nat.add (nsum (fun R => Nat.mul (pv4 p (ent R g) e0 e1 e2 e3 a0 a1 a2 a3) (pv4 p (ent R g') e4 e5 e6 e7 a4 a5 a6 a7)) T)
    (Nat.mul (Nat.mul (nsum (fun _ => 1) T) 1073741824) (Nat.mul (one4 e0 e1 e2 e3) (one4 e4 e5 e6 e7)))
def fB4 : Fun4 := fun T p g g' e0 e1 e2 e3 e4 e5 e6 e7 a0 a1 a2 a3 a4 a5 a6 a7 =>
  Nat.mul 32768 (Nat.add (Nat.mul (nsum (fun R => pv4 p (ent R g) e0 e1 e2 e3 a0 a1 a2 a3) T) (one4 e4 e5 e6 e7)) (Nat.mul (one4 e0 e1 e2 e3) (nsum (fun R => pv4 p (ent R g') e4 e5 e6 e7 a4 a5 a6 a7) T)))
/-- The digits are the sums of products plus `Kg = 2 ^ 40`, so they are not negative for at most 1024 rows. -/
def Kg : Nat := 1099511627776
def nid (a : Nat) : Nat := a
/-- part number `v` of `X`, if every part has `m` entries of 16 bits -/
def sl (m v X : Nat) : Nat := Nat.land (Nat.shiftRight X (Nat.mul 16 (Nat.mul m v))) (Nat.sub (Nat.pow 2 (Nat.mul 16 m)) 1)
/-- the three parts of `X`, changed by `G`, at the distance that belongs to the variable `e` -/
def sA (e m : Nat) (G : Nat → Nat) (X : Nat) : Nat := jo (sp e) (G (sl m 0 X)) (G (sl m 1 X)) (G (sl m 2 X))
/-- all entries of `X` as digits; the same numbers as `pv3` and `pv4`, computed faster -/
def spr3 (e0 e1 e2 X : Nat) : Nat := sA e0 9 (sA e1 3 (sA e2 1 nid)) X
def spr4 (e0 e1 e2 e3 X : Nat) : Nat := sA e0 27 (sA e1 9 (sA e2 3 (sA e3 1 nid))) X
/-- three parts of `w` bits in every block, moved to the distance `s`; `M` selects the first part of every block -/
def tri (w s M X : Nat) : Nat := jo s (Nat.land X M) (cp w M X) (cp (Nat.mul 2 w) M X)
/-- the number `m` in every block for the variables in the list -/
def bm (m : Nat) : List Nat → Nat
  | [] => m
  | e :: L => jo (sp e) (bm m L) (bm m L) (bm m L)
/-- the same numbers as `spr3` and `spr4`, computed for all blocks at once with much fewer operations -/
def sf3 (e0 e1 e2 X : Nat) : Nat := tri 16 (sp e2) (bm 65535 [e0, e1]) (tri 48 (sp e1) (bm 281474976710655 [e0]) (tri 144 (sp e0) (Nat.sub (Nat.pow 2 144) 1) X))
def sf4 (e0 e1 e2 e3 X : Nat) : Nat :=
  tri 16 (sp e3) (bm 65535 [e0, e1, e2]) (tri 48 (sp e2) (bm 281474976710655 [e0, e1]) (tri 144 (sp e1) (bm (Nat.sub (Nat.pow 2 144) 1) [e0]) (tri 432 (sp e0) (Nat.sub (Nat.pow 2 432) 1) X)))
/-- the same as `nsum`, for the evaluation in the kernel -/
noncomputable def nsumK (F : List Nat → Nat) (T : List (List Nat)) : Nat := List.rec (motive := fun _ => Nat) 0 (fun R _ ih => Nat.add (F R) ih) T
noncomputable def gram3 (T : List (List Nat)) (g g' : Nat) : Nat :=
  Nat.sub (Nat.add (nsumK (fun R => Nat.mul (sf3 5 4 3 (ix 0 R g)) (sf3 2 1 0 (ix 0 R g'))) T) (Nat.mul (Nat.add (Nat.mul (nsumK (fun _ => 1) T) 1073741824) Kg) (Nat.mul (one3 5 4 3) (one3 2 1 0))))
    (Nat.mul 32768 (Nat.add (Nat.mul (nsumK (fun R => sf3 5 4 3 (ix 0 R g)) T) (one3 2 1 0)) (Nat.mul (one3 5 4 3) (nsumK (fun R => sf3 2 1 0 (ix 0 R g')) T))))
noncomputable def gram4 (T : List (List Nat)) (g g' : Nat) : Nat :=
  Nat.sub (Nat.add (nsumK (fun R => Nat.mul (sf4 7 6 5 4 (ix 0 R g)) (sf4 3 2 1 0 (ix 0 R g'))) T) (Nat.mul (Nat.add (Nat.mul (nsumK (fun _ => 1) T) 1073741824) Kg) (Nat.mul (one4 7 6 5 4) (one4 3 2 1 0))))
    (Nat.mul 32768 (Nat.add (Nat.mul (nsumK (fun R => sf4 7 6 5 4 (ix 0 R g)) T) (one4 3 2 1 0)) (Nat.mul (one4 7 6 5 4) (nsumK (fun R => sf4 3 2 1 0 (ix 0 R g')) T))))
/-- all pairs of gaps -/
def tab (F : Nat → Nat → Nat) (L : List Nat) : List (List Nat) := L.map fun g => L.map fun g' => F g g'
/-- some rows of the table -/
def tabR (F : Nat → Nat → Nat) (L L' : List Nat) : List (List Nat) := L.map fun g => L'.map fun g' => F g g'
def gap_5 : List Nat := [0, 1, 2, 3, 4]
def gap_12 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
noncomputable def gt3 (T : List (List Nat)) : List (List Nat) :=
  match T with
  | [] => []
  | _ => tab (gram3 T) gap_5
noncomputable def gt4 (T : List (List Nat)) : List (List Nat) :=
  match T with
  | [] => []
  | _ => tab (gram4 T) gap_5

/-! ## Both directions and all names of the pages in one table -/
/-- the names `0, 1, 2` become `a, b, c` -/
noncomputable def pk (a b c x : Nat) : Nat := Nat.rec (motive := fun _ => Nat) a (fun y _ => Nat.rec (motive := fun _ => Nat) b (fun _ _ => c) y) x
def zero (_ : Nat) : Nat := 0
/-- only the names of the pages are changed -/
def sSame : List Step := [.f 0 0 [7, 6, 5, 4, 3, 2, 1], .f 1 1 [7, 6, 5, 4, 3, 2, 0], .f 2 2 [7, 6, 5, 4, 3, 1, 0], .f 3 3 [7, 6, 5, 4, 2, 1, 0],
  .f 4 4 [7, 6, 5, 3, 2, 1, 0], .f 7 7 [6, 5, 4, 3, 2, 1, 0], .f 5 5 [7, 6, 4, 3, 2, 1, 0], .f 6 6 [7, 5, 4, 3, 2, 1, 0]]
/-- the opposite direction around the circle: the two roots of the second part are exchanged -/
def sRef : List Step := [.f 0 0 [7, 6, 5, 4, 3, 2, 1], .f 1 1 [7, 6, 5, 4, 3, 2, 0], .f 4 4 [7, 6, 5, 3, 2, 1, 0], .f 5 5 [7, 6, 4, 3, 2, 1, 0],
  .m 6 8 [7, 5, 4, 3, 2, 1, 0], .f 7 6 [8, 5, 4, 3, 2, 1, 0], .f 8 7 [6, 5, 4, 3, 2, 1, 0], .m 2 8 [7, 6, 5, 4, 3, 1, 0], .f 3 2 [8, 7, 6, 5, 4, 1, 0], .f 8 3 [7, 6, 5, 4, 2, 1, 0]]
/-- number of the gaps of two vertices for the opposite direction -/
def rfl12 (g : Nat) : Nat := bif Nat.blt g 6 then Nat.sub 5 g else Nat.sub 17 g
/-- both roots of the second part on the same page as seen from the first root: two directions, two choices of the names -/
noncomputable def symA (T : List (List Nat)) (g g' : Nat) : Nat :=
  Nat.add (Nat.add (gram4 T g g') (run sSame (pk 0 2 1) zero (gram4 T g g'))) (Nat.add (run sRef nid zero (gram4 T (rfl12 g) (rfl12 g'))) (run sRef (pk 0 2 1) zero (gram4 T (rfl12 g) (rfl12 g'))))
/-- different pages: two directions -/
noncomputable def symB (T : List (List Nat)) (g g' : Nat) : Nat :=
  Nat.add (Nat.add (gram4 T g g') (run sRef (pk 1 0 2) zero (gram4 T (rfl12 g) (rfl12 g')))) (Nat.mul (Nat.mul 2 Kg) (ones 48 8))

/-! ## The terms -/
noncomputable def sdK (s p : Nat) (L : List Nat) : Nat := List.rec (motive := fun _ => Nat) (Nat.mod (Nat.add p s) 3) (fun c _ ih => bif Nat.beq c p then ih else c) L
noncomputable def eqK (p : Nat) (L : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun c _ ih => bif Nat.beq c p then ih else false) L
/-- tables without rows -/
def kb3 : Nat := Nat.mul Kg (ones 48 6)
def kb4 : Nat := Nat.mul Kg (ones 48 8)
/-- the entry for the gaps `g, g'` of a table of products; the pages `a, b` have the names 0 and 1 -/
noncomputable def bk (S : List Step) (v : Nat → Nat) (a b : Nat) (B : List (List Nat)) (g g' : Nat) : Nat :=
  frc (rn a b 0) fun p0 => frc (rn a b 1) fun p1 => frc (rn a b 2) fun p2 => run S (pk p0 p1 p2) v (ix 0 (ix [] B g) g')
noncomputable def bl (S : List Step) (v : Nat → Nat) (kb a b : Nat) (B : List (List Nat)) (g g' : Nat) : Nat :=
  List.rec (motive := fun _ => Nat) (run S nid v kb) (fun _ _ _ => bk S v a b B g g') B

/-- the packed values of `t1`, enlarged by `2 * Kg`; `v` contains the pages of the edges with a fixed page -/
noncomputable def M1 (S : List Step) (G : List (List (List (List Nat)))) (o : Bool) (r0 r1 r2 r3 r4 z z' : Nat) (e0 e1 e2 e3 e4 e5 : Nat) (v : Nat → Nat) : Nat :=
  bif srt o r0 r1 r2 r3 r4 then
    frc (v e0) fun a0 => frc (v e1) fun a1 => frc (v e2) fun a2 => frc (v e3) fun a3 => frc (v e4) fun a4 => frc (v e5) fun a5 =>
      stN e0 a0 fun c0 => stN e1 a1 fun c1 => stN e2 a2 fun c2 => stN e3 a3 fun c3 => stN e4 a4 fun c4 => stN e5 a5 fun c5 =>
        frc (sdK 1 c0 [c1, c2, c3, c4, c5]) fun b =>
          Nat.add
            (bl S v kb3 c0 b (ix [] (ix [] G (n3 0 (rn c0 b c1) (rn c0 b c2))) (n3 (rn c0 b c3) (rn c0 b c4) (rn c0 b c5))) (gap5 o r0 r1 r2 r3 r4 z) (gap5 o r0 r1 r2 r3 r4 z'))
            (bif eqK c0 [c1, c2, c3, c4, c5] then bl S v kb3 c0 (Nat.mod (Nat.add c0 2) 3) (ix [] (ix [] G 0) 0) (gap5 o r0 r1 r2 r3 r4 z) (gap5 o r0 r1 r2 r3 r4 z') else run S nid v kb3)
  else 0
/-- the packed values of `t2`, enlarged by `2 * Kg` -/
noncomputable def M2 (S : List Step) (G : List (List (List Nat))) (o : Bool) (r0 r1 r2 r3 r4 z z' : Nat) (e0 e1 e2 e3 : Nat) (v : Nat → Nat) : Nat :=
  bif srt o r0 r1 r2 r3 r4 then
    frc (v e0) fun a0 => frc (v e1) fun a1 => frc (v e2) fun a2 => frc (v e3) fun a3 =>
      stN e0 a0 fun c0 => stN e1 a1 fun c1 => stN e2 a2 fun c2 => stN e3 a3 fun c3 =>
        frc (sdK 1 c0 [c1, c2, c3]) fun b =>
          Nat.add
            (bl S v kb4 c0 b (ix [] G (n3 (rn c0 b c1) (rn c0 b c2) (rn c0 b c3))) (gap5 o r0 r1 r2 r3 r4 z) (gap5 o r0 r1 r2 r3 r4 z'))
            (bif eqK c0 [c1, c2, c3] then bl S v kb4 c0 (Nat.mod (Nat.add c0 2) 3) (ix [] G 0) (gap5 o r0 r1 r2 r3 r4 z) (gap5 o r0 r1 r2 r3 r4 z') else run S nid v kb4)
  else 0
/-- the packed values of `t3` for both directions, enlarged by `4 * Kg`; the edges `e2` and `e3` do not occur -/
noncomputable def M3 (S : List Step) (A B : List (List Nat)) (r0 r1 r2 u z u' z' : Nat) (e0 e1 e2 e3 : Nat) (v : Nat → Nat) : Nat :=
  bif cy false r0 r1 r2 then
    frc (v e0) fun a0 => frc (v e1) fun a1 =>
      stN e2 0 fun _ => stN e3 0 fun _ => stN e0 a0 fun c0 => stN e1 a1 fun c1 =>
        bif Nat.beq c0 c1 then bk S v c0 (Nat.mod (Nat.add c0 1) 3) A (gap33 false r0 r1 r2 u z) (gap33 false r0 r1 r2 u' z')
        else bk S v c0 c1 B (gap33 false r0 r1 r2 u z) (gap33 false r0 r1 r2 u' z')
  else 0
/-- `x` times `1 + W + W ^ 2` for all free variables in the list -/
def oneL : List Nat → Nat → Nat
  | [], x => x
  | e :: L, x => stN e 0 fun _ => oneL L x
/-- the variables `e` and `e'` have the same value -/
def M0 (x y u w e e' : Nat) (v : Nat → Nat) : Nat :=
  bif cyc x u y != cyc x w y then
    frc (v e) fun a => frc (v e') fun a' => oneL ((down 12).filter fun i => !(Nat.beq i e || Nat.beq i e')) (stN e a fun c => stN e' a' fun d => bif Nat.beq c d then 1 else 0)
  else 0
end BookCrossing.Flag
