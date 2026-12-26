import BookCrossing.Defs
/-!
# Normal drawings of `K_{3,4}`

In the normal drawing, the vertices lie on the circle in six groups `B₀ A₀ B₁ A₁ B₂ A₂`, and the edges between `A_u` and `B_v` are on page `u + v` (mod 3).
The definition `normal` says when a drawing of `K_{3,4}` is a part of it, up to rotation, reflection and names of the pages.
-/
namespace BookCrossing.Stable
open BookCrossing

def sel3 {α : Type} (a b c : α) : Fin 3 → α
  | 0 => a
  | 1 => b
  | 2 => c
def sel4 {α : Type} (a b c d : α) : Fin 4 → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

/-- Going around the circle from position `z`, position `p` comes before position `q`; `z` itself comes first. -/
def before (z p q : Nat) : Bool := if decide (p < z) = decide (q < z) then decide (p < q) else decide (q < z)

/-- The seven vertices as pairs (position, slot): a vertex of `A_u` has slot `2 u + 1`, a vertex of `B_v` has slot `2 v`. -/
def slots (x : Fin 3 → Nat) (y : Fin 4 → Nat) (u : Fin 3 → Nat) (v : Fin 4 → Nat) : List (Nat × Nat) :=
  [(x 0, 2 * u 0 + 1), (x 1, 2 * u 1 + 1), (x 2, 2 * u 2 + 1), (y 0, 2 * v 0), (y 1, 2 * v 1), (y 2, 2 * v 2), (y 3, 2 * v 3)]

/-- Going around the circle from some vertex `z` of the list, the slots (counted from the slot of `z`) never decrease. -/
def cyclic (L : List (Nat × Nat)) : Bool :=
  L.any fun z => L.all fun p => L.all fun q => !before z.1 p.1 q.1 || decide ((p.2 + 6 - z.2) % 6 ≤ (q.2 + 6 - z.2) % 6)

/-- the slots of the mirror image -/
def mirror (L : List (Nat × Nat)) : List (Nat × Nat) := L.map fun p => (p.1, (6 - p.2) % 6)

/-- `c i j = u i + v j` (mod 3) for some `u` and `v` -/
def additive (c : Fin 3 → Fin 4 → Nat) : Bool :=
  (List.finRange 3).all fun i => (List.finRange 4).all fun j => (c i j + c 0 0) % 3 == (c i 0 + c 0 j) % 3

/-- The order fits to the groups `u i = c i 0 + t` and `v j = c 0 j - c 0 0 - t`. -/
def ordered (x : Fin 3 → Nat) (y : Fin 4 → Nat) (c : Fin 3 → Fin 4 → Nat) (t : Nat) : Bool :=
  let L := slots x y (fun i => (c i 0 + t) % 3) (fun j => (c 0 j + 6 - c 0 0 - t) % 3)
  cyclic L || cyclic (mirror L)

/-- pairwise different positions in each part -/
def distinct (x : Fin 3 → Nat) (y : Fin 4 → Nat) : Bool :=
  (List.finRange 3).all (fun i => (List.finRange 3).all fun j => i == j || x i != x j) && (List.finRange 4).all fun i => (List.finRange 4).all fun j => i == j || y i != y j

/-- The drawing of `K_{3,4}` with positions `x`, `y` and pages `c` is a part of the normal drawing, up to rotation, reflection and names of the pages. -/
def normal (x : Fin 3 → Nat) (y : Fin 4 → Nat) (c : Fin 3 → Fin 4 → Nat) : Bool :=
  distinct x y && additive c && (ordered x y c 0 || ordered x y c 1 || ordered x y c 2)

section
variable {m n : Nat}
/-- the part of `D` on the vertices `i 0, i 1, i 2` and `j 0, …, j 3` is normal -/
def normalAt (D : BookDrawing m n 3) (i : Fin 3 → Fin m) (j : Fin 4 → Fin n) : Bool :=
  normal (fun s => D.a (i s)) (fun t => D.b (j t)) (fun s t => (D.page (i s) (j t)).val)

/-- number of tuples (with repetition) that are not normal -/
def abnormal (D : BookDrawing m n 3) : Nat :=
  sumFin m fun i0 => sumFin m fun i1 => sumFin m fun i2 => sumFin n fun j0 => sumFin n fun j1 => sumFin n fun j2 => sumFin n fun j3 =>
    if normalAt D (sel3 i0 i1 i2) (sel4 j0 j1 j2 j3) then 0 else 1
end

end BookCrossing.Stable
