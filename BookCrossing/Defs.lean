/-!
# Book drawings of complete bipartite graphs: definitions

A `k`-page book drawing of `K_{m,n}` places all `m + n` vertices on a line (the spine) and draws every edge in one of `k` half-planes (pages) bounded by the spine.
Only the order of the vertices and the page of every edge matter, so positions are natural numbers.
-/
namespace BookCrossing

/-- A book drawing of `K_{m,n}` with `k` pages: pairwise different positions for all vertices on the spine and a page for every edge. -/
structure BookDrawing (m n k : Nat) where
  /-- positions of the `m` vertices of the first part -/
  a : Fin m → Nat
  /-- positions of the `n` vertices of the second part -/
  b : Fin n → Nat
  a_inj : ∀ i j, a i = a j → i = j
  b_inj : ∀ p q, b p = b q → p = q
  ab : ∀ i p, a i ≠ b p
  /-- the page of the edge between `a i` and `b p` -/
  page : Fin m → Fin n → Fin k

/-- The chords with endpoints `x, y` and `u, v` alternate: one of `u, v` lies strictly between `x` and `y`, the other one strictly outside. -/
def Alternate (x y u v : Nat) : Prop :=
  (min x y < u ∧ u < max x y ∧ (v < min x y ∨ max x y < v)) ∨ (min x y < v ∧ v < max x y ∧ (u < min x y ∨ max x y < u))

instance (x y u v : Nat) : Decidable (Alternate x y u v) := by unfold Alternate; infer_instance

/-- `∑ i : Fin n, F i` -/
def sumFin (n : Nat) (F : Fin n → Nat) : Nat := ((List.finRange n).map F).sum

/-- Number of crossings: pairs of edges `a i – b p`, `a j – b q` with `p < q` on the same page whose endpoints alternate.
(Edges with a common endpoint never cross, so every crossing pair is counted exactly once.) -/
def crossings {m n k : Nat} (D : BookDrawing m n k) : Nat :=
  sumFin n fun p => sumFin n fun q => if p < q then
    sumFin m fun i => sumFin m fun j => if D.page i p = D.page j q ∧ Alternate (D.a i) (D.b p) (D.a j) (D.b q) then 1 else 0
  else 0

/-- `c` is the `k`-page crossing number of `K_{m,n}`: some drawing has `c` crossings and no drawing has fewer. -/
def IsBookCrossingNumber (m n k c : Nat) : Prop :=
  (∃ D : BookDrawing m n k, crossings D = c) ∧ ∀ D : BookDrawing m n k, c ≤ crossings D

end BookCrossing
