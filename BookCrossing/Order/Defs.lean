import BookCrossing.Defs
/-! # Drawings with a given order of the vertices: definitions -/
namespace BookCrossing

/-- `x` comes before `y` if we walk around the circle from the position `t` on. (Behind the last position we continue with the first one.) -/
def Before (t x y : Nat) : Prop := (t ≤ x ∧ x < y) ∨ (x < y ∧ y < t) ∨ (y < t ∧ t ≤ x)
instance (t x y : Nat) : Decidable (Before t x y) := by unfold Before; infer_instance

/-- the number of vertices in the class `c` -/
def classSize {m k : Nat} (α : Fin m → Fin k) (c : Fin k) : Nat := sumFin m fun i => if α i = c then 1 else 0

/-- The vertices have the same cyclic order as in the drawing of de Klerk, Pasechnik and Salazar: If we walk around the circle from a suitable position on, then the classes of both parts follow each other in the order `A₀, B₀, A₁, B₁, …`.
Here `α i` and `β p` are the numbers of the classes of the vertices. -/
def ClassOrder {m n k : Nat} (D : BookDrawing m n k) (α : Fin m → Fin k) (β : Fin n → Fin k) : Prop :=
  ∃ t, ∀ i p, Before t (D.a i) (D.b p) ↔ α i ≤ β p

/-- The order of the vertices is invariant under a rotation of the circle by `m / k + n / k` positions: If an arc from an a-vertex (which is counted) to another a-vertex (which is not) contains exactly `m / k` a-vertices, then it contains exactly `n / k` b-vertices. -/
def Periodic {m n k : Nat} (D : BookDrawing m n k) : Prop :=
  ∀ i j, (sumFin m fun l => if Before (D.a i) (D.a l) (D.a j) then 1 else 0) = m / k → (sumFin n fun p => if Before (D.a i) (D.b p) (D.a j) then 1 else 0) = n / k

/-- The vertices of the two parts alternate: between two vertices of the same part there is always a vertex of the other part. -/
def Alternating {m n k : Nat} (D : BookDrawing m n k) : Prop :=
  (∀ i j, D.a i < D.a j → ∃ p, D.a i < D.b p ∧ D.b p < D.a j) ∧ ∀ p q, D.b p < D.b q → ∃ i, D.b p < D.a i ∧ D.a i < D.b q

/-- six times the smallest number of crossings of a `k`-page drawing of `K_{n,n}` in which the vertices of the two parts alternate, where `s = ⌊n / k⌋` -/
def alternatingNumber (n k s : Nat) : Int :=
  6 * s ^ 2 * n ^ 2 - 6 * k * s ^ 2 * (s + 1) * n + 3 * k * s ^ 2 * (s + 1) ^ 2 + (k - 2) * n * s * (s + 1) * (2 * s + 1)

end BookCrossing
