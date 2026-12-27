import BookCrossing.Order.Count
import BookCrossing.OnePage.Count
/-! # The order of the vertices in a drawing -/
namespace BookCrossing.Order
open BookCrossing

theorem lsum_perm {ι : Type} (F : ι → Int) {L L' : List ι} (h : L.Perm L') : lsum F L = lsum F L' := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [lsum, ih]
  | swap a b L => simp only [lsum]; omega
  | trans _ _ h1 h2 => exact h1.trans h2
theorem lsum_range_S (F : Nat → Int) : ∀ n, lsum F (List.range n) = S n F
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, lsum_append, lsum_range_S F n, S_succ]; simp [lsum]

variable {m n k : Nat}
/-- the positions of the vertices, with numbers as arguments -/
def posA (D : BookDrawing m n k) (i : Nat) : Nat := if h : i < m then D.a ⟨i, h⟩ else 0
def posB (D : BookDrawing m n k) (p : Nat) : Nat := if h : p < n then D.b ⟨p, h⟩ else 0
/-- the page of an edge -/
def pageN (D : BookDrawing m n k) (i p : Nat) : Nat := if h : i < m ∧ p < n then (D.page ⟨i, h.1⟩ ⟨p, h.2⟩).val else 0

theorem posA_eq (D : BookDrawing m n k) {i : Nat} (h : i < m) : posA D i = D.a ⟨i, h⟩ := by simp [posA, h]
theorem posB_eq (D : BookDrawing m n k) {p : Nat} (h : p < n) : posB D p = D.b ⟨p, h⟩ := by simp [posB, h]
theorem pageN_eq (D : BookDrawing m n k) {i p : Nat} (h : i < m) (h' : p < n) : pageN D i p = (D.page ⟨i, h⟩ ⟨p, h'⟩).val := by simp [pageN, h, h']

/-- `K` is the order of the vertices of `D` along the spine, where `α a` and `β b` are the vertices with the numbers `a` and `b` in this order. -/
structure Sorted (D : BookDrawing m n k) (K : Circ m n) (α β : Nat → Nat) : Prop where
  ha : ∀ a, a < m → α a < m
  hb : ∀ b, b < n → β b < n
  sa : ∀ F : Nat → Int, S m (fun a => F (α a)) = S m F
  sb : ∀ F : Nat → Int, S n (fun b => F (β b)) = S n F
  aa : ∀ a a', a < m → a' < m → (K.pa a < K.pa a' ↔ posA D (α a) < posA D (α a'))
  ab : ∀ a b, a < m → b < n → (K.pa a < K.pb b ↔ posA D (α a) < posB D (β b))
  bb : ∀ b b', b < n → b' < n → (K.pb b < K.pb b' ↔ posB D (β b) < posB D (β b'))

/-- all vertices: the position, `true` for an a-vertex, and the number of the vertex -/
def verts (D : BookDrawing m n k) : List (Nat × Bool × Nat) := (List.range m).map (fun i => (posA D i, true, i)) ++ (List.range n).map fun p => (posB D p, false, p)
theorem verts_ne (D : BookDrawing m n k) : (verts D).Pairwise fun x y => x.1 ≠ y.1 := by
  have h1 : ∀ i j, i < m → j < m → i ≠ j → posA D i ≠ posA D j := fun i j hi hj hne e => by
    rw [posA_eq D hi, posA_eq D hj] at e
    exact hne (congrArg Fin.val (D.a_inj _ _ e))
  have h2 : ∀ i j, i < n → j < n → i ≠ j → posB D i ≠ posB D j := fun i j hi hj hne e => by
    rw [posB_eq D hi, posB_eq D hj] at e
    exact hne (congrArg Fin.val (D.b_inj _ _ e))
  have h3 : ∀ i p, i < m → p < n → posA D i ≠ posB D p := fun i p hi hp e => by
    rw [posA_eq D hi, posB_eq D hp] at e
    exact D.ab _ _ e
  unfold verts
  rw [List.pairwise_append]
  refine ⟨List.pairwise_map.2 ?_, List.pairwise_map.2 ?_, fun x hx y hy => ?_⟩
  · refine List.Pairwise.imp_of_mem (fun {i j} hi hj h => h1 i j (List.mem_range.1 hi) (List.mem_range.1 hj) (Nat.ne_of_lt h)) List.pairwise_lt_range
  · refine List.Pairwise.imp_of_mem (fun {i j} hi hj h => h2 i j (List.mem_range.1 hi) (List.mem_range.1 hj) (Nat.ne_of_lt h)) List.pairwise_lt_range
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    exact h3 i p (List.mem_range.1 hi) (List.mem_range.1 hp)
/-- the vertices in their order along the spine -/
theorem sorted_verts (D : BookDrawing m n k) : ∃ w : Nat → Nat × Bool × Nat, (∀ F : Nat × Bool × Nat → Int, S (m + n) (fun t => F (w t)) = S m (fun i => F (posA D i, true, i)) + S n fun p => F (posB D p, false, p)) ∧
    (∀ s t, s < t → t < m + n → (w s).1 < (w t).1) ∧ ∀ t, t < m + n → (∃ i, i < m ∧ w t = (posA D i, true, i)) ∨ ∃ p, p < n ∧ w t = (posB D p, false, p) := by
  obtain ⟨W, hW⟩ : ∃ W, W = (verts D).mergeSort fun x y => decide (x.1 ≤ y.1) := ⟨_, rfl⟩
  have hp : W.Perm (verts D) := by rw [hW]; exact List.mergeSort_perm _ _
  have hl : W.length = m + n := by rw [hp.length_eq]; simp [verts]
  have hs : W.Pairwise fun x y => x.1 ≤ y.1 := by
    have := List.pairwise_mergeSort (le := fun x y : Nat × Bool × Nat => decide (x.1 ≤ y.1)) (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega) (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (verts D)
    rw [← hW] at this
    exact this.imp fun h => by simpa using h
  have hn : W.Pairwise fun x y => x.1 ≠ y.1 := (hp.pairwise_iff fun h => Ne.symm h).2 (verts_ne D)
  have hget : ∀ t, (h : t < m + n) → W.getD t (0, false, 0) = W[t]'(by omega) := fun t h => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  refine ⟨fun t => W.getD t (0, false, 0), fun F => ?_, fun s t h1 h2 => ?_, fun t ht => ?_⟩
  · have h1 : ∀ L : List (Nat × Bool × Nat), lsum F L = S L.length fun t => F (L.getD t (0, false, 0)) := fun L => by
      induction L with
      | nil => rfl
      | cons a L ih => rw [List.length_cons, S_succ', lsum, ih]; simp
    rw [← hl, ← h1, lsum_perm F hp]
    unfold verts
    rw [lsum_append, lsum_map, lsum_map, lsum_range_S, lsum_range_S]
  · dsimp only
    rw [hget s (by omega), hget t h2]
    have h3 := List.pairwise_iff_getElem.1 hs s t (by omega) (by omega) h1
    have h4 := List.pairwise_iff_getElem.1 hn s t (by omega) (by omega) h1
    omega
  · dsimp only
    rw [hget t ht]
    have h1 := hp.mem_iff.1 (List.getElem_mem (l := W) (n := t) (by omega))
    unfold verts at h1
    rcases List.mem_append.1 h1 with h1 | h1
    · obtain ⟨i, hi, e⟩ := List.mem_map.1 h1
      exact Or.inl ⟨i, List.mem_range.1 hi, e.symm⟩
    · obtain ⟨i, hi, e⟩ := List.mem_map.1 h1
      exact Or.inr ⟨i, List.mem_range.1 hi, e.symm⟩
end BookCrossing.Order
