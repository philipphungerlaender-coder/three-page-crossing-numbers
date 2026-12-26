import BookCrossing.Cyclic.Swap
/-! Certificates with weights of pairs: what the kernel computes. The weight of two page functions is `w f + w f' - ∑ g f * g f'` with functions `w` and `g` that are stored as packed tables over all partitions. -/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (W upd ones okN)

noncomputable def addL {ι : Type} (F : ι → Nat) (L : List ι) : Nat := List.rec (motive := fun _ => Nat) 0 (fun t _ ih => Nat.add (F t) ih) L
noncomputable def lo3 (b d q : Nat) (xs : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) [] (fun x _ ih => third b d x q :: ih) xs
/-- runs through all partitions `f`; at every leaf `p` gets `f`, the entries of the tables `xs` at `f`, and the entries of three trees at the parts of `f` -/
noncomputable def all3g {α : Type} (p : (Nat → Nat) → List Nat → α → α → α → Bool) (b d : Nat) : (Nat → Nat) → List Nat → T α d → T α d → T α d → Bool :=
  Nat.rec (motive := fun d => (Nat → Nat) → List Nat → T α d → T α d → T α d → Bool) (fun f xs x y z => p f xs x y z)
    (fun d ih f xs x y z => and (ih (upd f d 0) (lo3 b d 0 xs) x.2 y.1 z.1) (and (ih (upd f d 1) (lo3 b d 1 xs) x.1 y.2 z.1) (ih (upd f d 2) (lo3 b d 2 xs) x.1 y.1 z.2))) d

/-- all entries of a packed table are at most `n`; the check succeeds if in addition `n + 1` is a power of two -/
noncomputable def okT3 (b m n x : Nat) : Bool := and (Nat.blt x (W b m)) (and (Nat.blt n (Nat.pow 2 b)) (Nat.beq (Nat.land x (Nat.mul n (ones b m))) x))

/-- `∑ R [f' j = q]` over the edges `j < n` that cross the edge `i` -/
def rowW (b m d i q R : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => Nat.add (rowW b m d i q R j) (bif X m d i j then Nat.land R (msk b j q m) else 0)
noncomputable def sel (q x y z : Nat) : Nat := Nat.rec (motive := fun _ => Nat) x (fun q' _ => Nat.rec (motive := fun _ => Nat) y (fun _ _ => z) q') q
/-- the packed number `R`, multiplied digit by digit with the number of crossings on the edges `i < n` -/
noncomputable def crW (b m d R : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => Nat.add (crW b m d R f i) (sel (f i) (rowW b m d i 0 R m) (rowW b m d i 1 R m) (rowW b m d i 2 R m))

/-- a branch of a table: the last four a-vertices are on the pages `x1`, `x2`, `x3`, `x4`, and the table belongs to page `q` -/
def sub4 {α : Type} {k : Nat} (q x1 x2 x3 x4 : Nat) (t : T α (k + 4)) : T α k :=
  let t1 : T α (k + 3) := bif Nat.beq x1 q then t.2 else t.1
  let t2 : T α (k + 2) := bif Nat.beq x2 q then t1.2 else t1.1
  let t3 : T α (k + 1) := bif Nat.beq x3 q then t2.2 else t2.1
  bif Nat.beq x4 q then t3.2 else t3.1

/-- A certificate with weights for `m = k + 4`, digits of `c + 1` bits: functions `rT` and `rS` whose squares are used in all rotations, a table `wt` of the weights, which are at most `wm`,
and the functions `gs` of second order (offset and table). The inequality is `squares ≤ M * weight * (a * crossings - l)`. -/
structure WC where
  k : Nat
  c : Nat
  rT : List CFn
  rS : List CFn
  M : Nat
  a : Nat
  l : Nat
  wm : Nat
  wt : Nat
  gs : List (Nat × Nat)

namespace WC
/-- the squares -/
noncomputable def C (Q : WC) : CC := ⟨Q.k + 1, Q.c, 0, 0, Q.rT, Q.rS, [], []⟩
variable (Q : WC)
/-- `∑ o ^ 2` -/
noncomputable def ks : Nat := addL (fun t => Nat.mul t.1 t.1) Q.gs
/-- part of the weights that depends only on the second page function -/
noncomputable def vs : Nat := Nat.add Q.wt (addL (fun t => Nat.mul t.1 t.2) Q.gs)
/-- `2 ^ c - 1 +` weight, for all second page functions; `xs` are the entries at the first one -/
noncomputable def rowT (xs : List Nat) : Nat :=
  Nat.sub (Nat.add Q.vs (Nat.mul (Nat.add (Nat.pow 2 Q.C.c) (dotL (1 :: Q.gs.map Prod.fst) xs)) (ones Q.C.b Q.C.m)))
    (Nat.add (dotL (0 :: Q.gs.map Prod.snd) xs) (Nat.mul (Nat.add Q.ks 1) (ones Q.C.b Q.C.m)))
/-- the weights -/
noncomputable def rowR (xs : List Nat) : Nat := Nat.add (Nat.sub (Q.rowT xs) Q.C.top) (ones Q.C.b Q.C.m)
/-- check of a row; `n` contains `2 ^ c -` squares -/
noncomputable def rowOk (d : Nat) (f : Nat → Nat) (xs : List Nat) (n : Nat) : Bool :=
  and (okN Q.C.top (Q.rowT xs))
    (okN Q.C.top (Nat.sub (Nat.add n (Nat.mul (Nat.mul Q.a Q.M) (crW Q.C.b Q.C.m d (Q.rowR xs) f Q.C.m))) (Nat.mul (Nat.mul Q.l Q.M) (Q.rowR xs))))
/-- page function with given last four values -/
def top4 (k x1 x2 x3 x4 : Nat) : Nat → Nat := upd (upd (upd (upd (fun _ => 0) (k + 3) x1) (k + 2) x2) (k + 1) x3) k x4
/-- check for the distance `d` and all partitions at the first vertex whose last four values are `x1`, `x2`, `x3`, `x4` -/
noncomputable def check (d x1 x2 x3 x4 : Nat) : Bool :=
  all3g (fun f xs u v w => Q.rowOk d f xs (Nat.add u (Nat.add v (Nat.add w (Q.C.stat d))))) Q.C.b Q.k (top4 Q.k x1 x2 x3 x4)
    (lo3 Q.C.b Q.k x4 (lo3 Q.C.b (Q.k + 1) x3 (lo3 Q.C.b (Q.k + 2) x2 (lo3 Q.C.b (Q.k + 3) x1 (Q.wt :: Q.gs.map Prod.snd)))))
    (sub4 0 x1 x2 x3 x4 (Q.C.leaf d 0 1 2)) (sub4 1 x1 x2 x3 x4 (Q.C.leaf d 1 0 2)) (sub4 2 x1 x2 x3 x4 (Q.C.leaf d 2 0 1))

/-- the digits stay below `2 ^ (c + 1)` -/
noncomputable def cap (d : Nat) : Bool :=
  and (Q.C.cap d) (and (Nat.ble (Nat.add (Nat.mul 5 Q.ks) 1) (Nat.pow 2 Q.C.c)) (and (Nat.blt (Nat.add (Nat.mul 2 Q.wm) (Nat.mul 4 Q.ks)) (Nat.pow 2 Q.C.c))
    (and (Nat.ble (Nat.add (Nat.mul (Nat.mul Q.l Q.M) (Nat.add (Nat.mul 2 Q.wm) Q.ks)) (Nat.add (Nat.mul 9 (ws (Q.C.iT 0 d))) (Nat.mul 12 (ws (Q.C.iS 0 d))))) (Nat.pow 2 Q.C.c))
      (Nat.blt (Nat.add (Nat.mul (Nat.mul Q.a Q.M) (Nat.mul (Nat.add (Nat.mul 2 Q.wm) Q.ks) (Nat.mul Q.C.m Q.C.m))) (Nat.add (Nat.mul 9 (ws (Q.C.iT 0 d))) (Nat.mul 12 (ws (Q.C.iS 0 d))))) (Nat.pow 2 Q.C.c)))))
/-- the tables of the weights are small enough -/
noncomputable def okW : Bool := and (okT3 Q.C.b Q.C.m Q.wm Q.wt) (Q.gs.all fun t => and (Nat.blt 0 t.1) (okT3 Q.C.b Q.C.m (Nat.sub (Nat.mul 2 t.1) 1) t.2))
/-- the tables of the weights do not change if the pages `p` and `p + 1` are exchanged -/
noncomputable def inv (p : Nat) : Bool := and (Nat.beq (permN Q.C.b Q.C.m p Q.wt Q.C.m) Q.wt) (Q.gs.all fun t => Nat.beq (permN Q.C.b Q.C.m p t.2 Q.C.m) t.2)
end WC
end BookCrossing.Cyclic
