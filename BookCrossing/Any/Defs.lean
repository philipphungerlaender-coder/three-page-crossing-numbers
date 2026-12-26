import BookCrossing.Near.Defs
/-!
# Drawings that are close to the normal drawing, for all `m` and `n`

The same definitions as in `Near/Defs.lean`, but `m` and `n` need not be divisible by 3.
-/
namespace BookCrossing.Stable
open BookCrossing

/-- The drawing is close to the normal drawing: every deviation is at most the fraction `1 / L`. Here `a` and `b` stand for a third of `m` and `n`, rounded up. -/
structure NearAny {m n : Nat} (L a b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Prop where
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

/-- The drawing is close to the normal drawing on the whole; single vertices may differ. -/
structure GlobalAny {m n : Nat} (L a b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Prop where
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
end BookCrossing.Stable
