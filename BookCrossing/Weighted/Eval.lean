import BookCrossing.Weighted.Forms
import BookCrossing.Cyclic.PackS
/-! What the kernel computes: for every partition of the a-vertices at the first b-vertex one large number that contains the values for all partitions at the second one.
All tables are first combined on subsets (`2 ^ m` digits) and only then expanded to partitions (`3 ^ m` digits). -/
namespace BookCrossing.Weighted
open BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (W ones okN)

/-! ### Lists of packed tables -/
noncomputable def lo (c : Nat) (xs : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) [] (fun x _ ih => Nat.mod x c :: ih) xs
noncomputable def hi (c : Nat) (xs : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) [] (fun x _ ih => Nat.div x c :: ih) xs
/-- tree over all subsets; at every leaf `fin` is applied to the list of entries -/
noncomputable def treeU {α : Type} (fin : List Nat → α) (b d : Nat) : List Nat → T α d :=
  Nat.rec (motive := fun d => List Nat → T α d) (fun xs => fin xs) (fun d ih xs => (ih (lo (cut b d) xs), ih (hi (cut b d) xs))) d
/-- `∑ x * y` over two lists -/
noncomputable def dotL (ys : List Nat) : List Nat → Nat :=
  List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0) (fun y _ ih xs => List.rec (motive := fun _ => Nat) 0 (fun x xs' _ => Nat.add (Nat.mul x y) (ih xs')) xs) ys
/-- `∑ F t` over a list -/
noncomputable def sumI (F : It → Nat) (L : List It) : Nat := List.rec (motive := fun _ => Nat) 0 (fun t _ ih => Nat.add (F t) ih) L

/-- packed number of `s ↦ [j ∈ s]` -/
def indS (b j : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => bif Nat.beq j k then Nat.mul (cut b k) (onesS b k) else Nat.add (indS b j k) (Nat.mul (cut b k) (indS b j k))
/-- crossings of the edge to `i` with the edges to the vertices below `n` -/
def rowX (b m d i : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => Nat.add (rowX b m d i j) (bif X m d i j then indS b j m else 0)

/-- a branch of a table: the last four a-vertices are on the pages `x1`, `x2`, `x3`, `x4`, and the table belongs to page `q` -/
def sub4 {α : Type} {k : Nat} (q x1 x2 x3 x4 : Nat) (t : T α (k + 4)) : T α k :=
  let t1 : T α (k + 3) := bif Nat.beq x1 q then t.2 else t.1
  let t2 : T α (k + 2) := bif Nat.beq x2 q then t1.2 else t1.1
  let t3 : T α (k + 1) := bif Nat.beq x3 q then t2.2 else t2.1
  bif Nat.beq x4 q then t3.2 else t3.1

/-- weights with half ranges: `∑ e o ^ 2` -/
def ws : List It → Nat
  | [] => 0
  | t :: L => Nat.add (Nat.mul t.e (Nat.mul t.o t.o)) (ws L)

namespace CC
variable (C : CC)
/-- `2 * o - y` for all entries `y` of a table -/
def co (o y : Nat) : Nat := Nat.sub (Nat.mul (Nat.mul 2 o) (onesS C.b C.m)) y
/-- `∑ 2 o e Y` -/
noncomputable def tot (d : Nat) : Nat := sumI (fun t => Nat.mul (Nat.mul (Nat.mul 2 t.o) t.e) t.Y) (C.iS 0 d)
/-- `∑ o e (2 o - X)` -/
noncomputable def kap (d : Nat) : Nat := sumI (fun t => Nat.mul (Nat.mul t.o t.e) (C.co t.o t.X)) (C.iT 0 d)
/-- part that depends only on the second vertex, on subsets -/
noncomputable def stS (d : Nat) : Nat :=
  Nat.add (sumI (fun t => Nat.mul (Nat.mul (Nat.mul 4 t.o) t.e) (C.co t.o t.Y)) (C.iS 0 d)) (sumI (fun t => Nat.mul (Nat.mul (Nat.mul 3 t.o) t.e) t.Y) (C.iT 0 d))
/-- `2 ^ c - lam - 27 ∑ e o ^ 2 - 24 ∑ e o ^ 2` -/
def shift (d : Nat) : Nat := Nat.sub (Nat.pow 2 C.c) (Nat.add C.lam (Nat.add (Nat.mul 27 (ws (C.iT 0 d))) (Nat.mul 24 (ws (C.iS 0 d)))))
noncomputable def stat (d : Nat) : Nat :=
  Nat.add (Nat.add (xp C.b C.m 0 (C.stS d)) (Nat.add (xp C.b C.m 1 (C.stS d)) (xp C.b C.m 2 (C.stS d)))) (Nat.mul (C.shift d) (ones C.b C.m))
def top : Nat := Nat.mul (Nat.pow 2 C.c) (ones C.b C.m)

/-- `∑ e x Y` for all subsets at the first vertex -/
noncomputable def tabS (d : Nat) : T Nat C.m := treeU (dotL ((C.iS 0 d).map fun t => Nat.mul t.e t.Y)) C.b C.m ((C.iS 0 d).map It.X)
/-- `∑ e x (2 o - Y) + ∑ o e (2 o - x)` for all subsets at the first vertex -/
noncomputable def tabT (d : Nat) : T Nat C.m := treeU (dotL (onesS C.b C.m :: (C.iT 0 d).map fun t => Nat.mul t.e (C.co t.o t.Y))) C.b C.m (C.kap d :: (C.iT 0 d).map It.X)
/-- crossings, multiplied by `M` -/
noncomputable def tabX (d : Nat) : T Nat C.m := addR (fun i => Nat.mul C.M (rowX C.b C.m d i C.m)) C.m 0
/-- entry for a page: `x` crossings, `u` and `w` from the tables above -/
noncomputable def leafE (d q q1 q2 x u w : Nat) : Nat :=
  Nat.add (xp C.b C.m q (Nat.add x (Nat.add (Nat.mul 2 (Nat.sub (C.tot d) u)) w))) (Nat.add (xp C.b C.m q1 (Nat.add u w)) (xp C.b C.m q2 (Nat.add u w)))
noncomputable def leaf (d q q1 q2 : Nat) : T Nat C.m :=
  Cert.leaf.zipR (fun x uw => C.leafE d q q1 q2 x uw.1 uw.2) C.m (C.tabX d) (Cert.leaf.zipR (fun u w => (u, w)) C.m (C.tabS d) (C.tabT d))
/-- check for the distance `d` and all partitions at the first vertex whose last four values are `x1`, `x2`, `x3`, `x4` -/
noncomputable def check (d x1 x2 x3 x4 : Nat) : Bool :=
  all3 (fun a b c => okN C.top (Nat.add a (Nat.add b (Nat.add c (C.stat d))))) C.k (sub4 0 x1 x2 x3 x4 (C.leaf d 0 1 2)) (sub4 1 x1 x2 x3 x4 (C.leaf d 1 0 2)) (sub4 2 x1 x2 x3 x4 (C.leaf d 2 0 1))

/-- the digits stay below `2 ^ (c + 1)` -/
def cap (d : Nat) : Bool :=
  Nat.ble (Nat.add C.lam (Nat.add (Nat.mul 27 (ws (C.iT 0 d))) (Nat.mul 24 (ws (C.iS 0 d))))) (Nat.pow 2 C.c) &&
    Nat.blt (Nat.add (Nat.mul C.M (Nat.mul C.m C.m)) (Nat.mul 12 (Nat.add (ws (C.iT 0 d)) (ws (C.iS 0 d))))) (Nat.pow 2 C.c)

/-- all entries of a packed table are below `n` -/
noncomputable def below (b n d : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun x => Nat.blt x n) (fun d ih x => and (ih (Nat.mod x (cut b d))) (ih (Nat.div x (cut b d)))) d
/-- a table is small enough and all its entries are below `2 * o` -/
noncomputable def okTab (o x : Nat) : Bool := and (Nat.blt x (cut C.b C.m)) (below C.b (Nat.mul 2 o) C.m x)
end CC
end BookCrossing.Weighted
