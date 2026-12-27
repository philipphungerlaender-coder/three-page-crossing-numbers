import BookCrossing.Defs
/-!
# Drawings that are close to the construction

In the construction by de Klerk, Pasechnik and Salazar, the vertices lie on the circle in six groups `B₀ A₀ B₁ A₁ B₂ A₂`, and the edges between `A_i` and `B_j` are on page `i + j` (mod 3).

Sections on the line: `B₀` (right part), `A₀`, `B₁`, `A₁`, `B₂`, `A₂`, `B₀` (left part), with the numbers 0 to 6.
So the line begins inside the group `B₀`. Vertices of neighbouring sections may be in the wrong order, all other pairs are in the right order.
-/
namespace BookCrossing.Stable
open BookCrossing

/-- number of indices with a property -/
def count {n : Nat} (p : Fin n → Prop) [DecidablePred p] : Nat := sumFin n fun i => if p i then 1 else 0

section
variable {m n : Nat} (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat)

/-- group of a vertex of the second part: section `2 j` and, for `j = 0`, also section 6 -/
def gb (v : Fin n) : Nat := sb v / 2 % 3
/-- group of a vertex of the first part: section `2 i + 1` -/
def ga (s : Fin m) : Nat := sa s / 2
/-- page of the edge minus its page in the normal drawing (mod 3); 0 means normal -/
def off (v : Fin n) (s : Fin m) : Nat := ((D.page s v).val + 6 - gb sb v - ga sa s) % 3
/-- `v` is left of `w` in the same group; the left part of `B₀` is at the end of the line -/
def lb (v w : Fin n) : Prop := sb v = sb w ∧ D.b v < D.b w ∨ sb v = 6 ∧ sb w = 0
/-- `s` is left of `t` in the same group -/
def la (s t : Fin m) : Prop := sa s = sa t ∧ D.a s < D.a t
/-- vertices of neighbouring sections in the wrong order -/
def inv (v : Fin n) (s : Fin m) : Prop := sa s = sb v + 1 ∧ D.a s < D.b v ∨ sb v = sa s + 1 ∧ D.b v < D.a s

instance (v w : Fin n) : Decidable (lb D sb v w) := by unfold lb; infer_instance
instance (s t : Fin m) : Decidable (la D sa s t) := by unfold la; infer_instance
instance (v : Fin n) (s : Fin m) : Decidable (inv D sb sa v s) := by unfold inv; infer_instance
end

/-- The drawing is close to the normal drawing on the whole; single vertices may differ. -/
structure Regular {m n : Nat} (L a b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Prop where
  rb : ∀ v, sb v = 0 ∨ sb v = 2 ∨ sb v = 4 ∨ sb v = 6
  ra : ∀ s, sa s = 1 ∨ sa s = 3 ∨ sa s = 5
  -- sections that are not neighbours are in the right order
  obb : ∀ v w, sb v + 2 ≤ sb w → D.b v < D.b w
  oaa : ∀ s t, sa s + 2 ≤ sa t → D.a s < D.a t
  oba : ∀ v s, sb v + 2 ≤ sa s → D.b v < D.a s
  oab : ∀ v s, sa s + 2 ≤ sb v → D.a s < D.b v
  -- the groups have almost the same size
  sizea : ∀ i, i < 3 → L * count (fun s => ga sa s = i) ≤ L * a + a ∧ L * a ≤ L * count (fun s => ga sa s = i) + a
  sizeb : ∀ j, j < 3 → L * count (fun v => gb sb v = j) ≤ L * b + b ∧ L * b ≤ L * count (fun v => gb sb v = j) + b
  -- few wrong pages and few pairs in the wrong order altogether
  total : L * sumFin n (fun v => count fun s => off D sb sa v s ≠ 0) ≤ a * b
  invtotal : L * sumFin n (fun v => count fun s => inv D sb sa v s) ≤ a * b
  -- every vertex: at most nine tenths of a group in the wrong order
  invb : ∀ v, 10 * count (fun s => inv D sb sa v s) ≤ 9 * a
  inva : ∀ s, 10 * count (fun v => inv D sb sa v s) ≤ 9 * b

/-- The drawing is close to the normal drawing: every deviation is at most the fraction `1 / L`. Here `a` and `b` stand for a third of `m` and `n`, rounded up. -/
structure Close {m n : Nat} (L a b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Prop where
  rb : ∀ v, sb v = 0 ∨ sb v = 2 ∨ sb v = 4 ∨ sb v = 6
  ra : ∀ s, sa s = 1 ∨ sa s = 3 ∨ sa s = 5
  -- sections that are not neighbours are in the right order
  obb : ∀ v w, sb v + 2 ≤ sb w → D.b v < D.b w
  oaa : ∀ s t, sa s + 2 ≤ sa t → D.a s < D.a t
  oba : ∀ v s, sb v + 2 ≤ sa s → D.b v < D.a s
  oab : ∀ v s, sa s + 2 ≤ sb v → D.a s < D.b v
  -- the groups have almost the same size
  sizea : ∀ i, i < 3 → L * count (fun s => ga sa s = i) ≤ L * a + a ∧ L * a ≤ L * count (fun s => ga sa s = i) + a
  sizeb : ∀ j, j < 3 → L * count (fun v => gb sb v = j) ≤ L * b + b ∧ L * b ≤ L * count (fun v => gb sb v = j) + b
  -- every vertex: few wrong pages to the opposite group (`B_j` and `A_{j+1}`)
  oppb : ∀ v, L * count (fun s => ga sa s = (gb sb v + 1) % 3 ∧ off D sb sa v s ≠ 0) ≤ a
  oppa : ∀ s, L * count (fun v => ga sa s = (gb sb v + 1) % 3 ∧ off D sb sa v s ≠ 0) ≤ b
  -- few wrong pages to the right neighbour if there are enough vertices of the own group on the right, same on the left
  rightb : ∀ v, b ≤ 8 * count (fun w => lb D sb v w) → L * count (fun s => ga sa s = gb sb v ∧ off D sb sa v s ≠ 0) ≤ a
  leftb : ∀ v, b ≤ 8 * count (fun w => lb D sb w v) → L * count (fun s => ga sa s = (gb sb v + 2) % 3 ∧ off D sb sa v s ≠ 0) ≤ a
  righta : ∀ s, a ≤ 8 * count (fun t => la D sa s t) → L * count (fun v => gb sb v = (ga sa s + 1) % 3 ∧ off D sb sa v s ≠ 0) ≤ b
  lefta : ∀ s, a ≤ 8 * count (fun t => la D sa t s) → L * count (fun v => gb sb v = ga sa s ∧ off D sb sa v s ≠ 0) ≤ b
  -- few wrong pages altogether
  total : L * sumFin n (fun v => count fun s => off D sb sa v s ≠ 0) ≤ a * b
  -- every vertex: few pairs in the wrong order
  invb : ∀ v, L * count (fun s => inv D sb sa v s) ≤ a
  inva : ∀ s, L * count (fun v => inv D sb sa v s) ≤ b
end BookCrossing.Stable
