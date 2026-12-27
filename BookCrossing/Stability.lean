import BookCrossing.Near.Global
/-!
# Stability: the construction is essentially the only drawing that is asymptotically optimal

`almost_optimal_Kmn`: if a drawing has at most `(1 / 36 + δ) m² n²` crossings, then six arcs of the circle contain almost all vertices of the groups `A₀, B₀, A₁, B₁, A₂, B₂`, and almost all edges between `A_i` and `B_j` are on page `i + j`.
This follows from `exists_regular_sparse`. There are only few pairs of vertices of neighbouring groups in the wrong order. So between any two neighbouring groups there is a position with only few vertices on the wrong side (`cut`).
-/
namespace BookCrossing

/-- The six positions `c 0, …, c 5` divide the circle into six arcs with the numbers 0 to 5 in cyclic order, and `arc c r x` is the number of the arc that contains the position `x`:
it is `r` at the left end of the line and increases by 1 (modulo 6) at each of the six positions. -/
def arc (c : Fin 6 → Nat) (r x : Nat) : Nat := (r + sumFin 6 fun t => if c t ≤ x then 1 else 0) % 6
end BookCrossing

namespace BookCrossing.Struct
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Stable

/-! ## Positions between two groups -/
/-- a position with at most `q` vertices of the left group `S` on its right and at most `r` vertices of the right group `T` on its left -/
theorem cut {k l : Nat} (f : Fin k → Nat) (g : Fin l → Nat) (hf : ∀ i j, f i = f j → i = j) (S : Fin k → Prop) (T : Fin l → Prop) (q r : Nat)
    (h : (sumFin l fun y => cn fun x => S x ∧ T y ∧ g y < f x) < q * r) :
    ∃ z, cn (fun x => S x ∧ z ≤ f x) ≤ q ∧ cn (fun y => T y ∧ g y < z) ≤ r ∧ (z = 0 ∨ ∃ x, S x ∧ f x + 1 = z) := by
  have top : cn (fun x => S x ∧ sumFin k f + 1 ≤ f x) ≤ q := by
    refine Nat.le_trans (Nat.le_of_eq (Nat.eq_zero_of_not_pos fun h => ?_)) (Nat.zero_le q)
    obtain ⟨i, _, hi⟩ := cn_exists h
    have := single_le f i
    omega
  have least : ∀ z, cn (fun x => S x ∧ z ≤ f x) ≤ q → ∃ z', cn (fun x => S x ∧ z' ≤ f x) ≤ q ∧ (z' = 0 ∨ ∃ w, z' = w + 1 ∧ q < cn fun x => S x ∧ w ≤ f x) := by
    intro z
    induction z with
    | zero => exact fun h => ⟨0, h, Or.inl rfl⟩
    | succ z ih =>
      intro h
      by_cases h' : cn (fun x => S x ∧ z ≤ f x) ≤ q
      · exact ih h'
      · exact ⟨z + 1, h, Or.inr ⟨z, rfl, Nat.not_le.1 h'⟩⟩
  obtain ⟨z, h1, hz⟩ := least _ top
  rcases hz with rfl | ⟨w, rfl, h2⟩
  · refine ⟨0, h1, Nat.le_trans (Nat.le_of_eq (Nat.eq_zero_of_not_pos fun h => ?_)) (Nat.zero_le r), Or.inl rfl⟩
    obtain ⟨i, _, hi⟩ := cn_exists h
    omega
  · obtain ⟨x, ⟨x1, x2⟩, x3⟩ := cn_exists_not (Nat.lt_of_le_of_lt h1 h2)
    have x4 : f x = w := by
      have : f x < w + 1 := Nat.not_le.1 fun h => x3 ⟨x1, h⟩
      omega
    refine ⟨w + 1, h1, ?_, Or.inr ⟨x, x1, by omega⟩⟩
    -- at least `q` vertices of the left group are on the right
    have h3 : cn (fun x => S x ∧ w ≤ f x) ≤ cn (fun x => S x ∧ w + 1 ≤ f x) + 1 := by
      have k := cn_or (fun x => S x ∧ w + 1 ≤ f x) (fun x' => x' = x)
      rw [cn_eq] at k
      refine Nat.le_trans (cn_mono fun x' h => ?_) k
      by_cases e : f x' = w
      · exact Or.inr (hf _ _ (by omega))
      · exact Or.inl ⟨h.1, by omega⟩
    have h4 := sum_ge (p := fun y => T y ∧ g y < w + 1) (fun y => cn fun x => S x ∧ T y ∧ g y < f x) q fun y hy =>
      Nat.le_trans (by omega : q ≤ cn fun x => S x ∧ w + 1 ≤ f x) (cn_mono fun x hx => ⟨hx.1, hy.1, by omega⟩)
    refine Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right (a := q) ?_)
    rw [Nat.mul_comm r]; exact Nat.lt_of_le_of_lt h4 h

/-! ## The six arcs for a drawing that is close to the construction -/
section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- a position between the section `t` of the second part and the section `t + 1` of the first part -/
def CutB (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (q r t z : Nat) : Prop :=
  cn (fun v => sb v = t ∧ z ≤ D.b v) ≤ r ∧ cn (fun s => sa s = t + 1 ∧ D.a s < z) ≤ q ∧ (z = 0 ∨ ∃ v, sb v = t ∧ D.b v + 1 = z)
/-- a position between the section `t` of the first part and the section `t + 1` of the second part -/
def CutA (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (q r t z : Nat) : Prop :=
  cn (fun s => sa s = t ∧ z ≤ D.a s) ≤ q ∧ cn (fun v => sb v = t + 1 ∧ D.b v < z) ≤ r ∧ (z = 0 ∨ ∃ s, sa s = t ∧ D.a s + 1 = z)

theorem few_inv (h : Regular L a b D sb sa) {q r : Nat} (hqr : a * b < L * (q * r)) : (sumFin n fun v => cn fun s => inv D sb sa v s) < q * r := by
  have k := h.invtotal
  simp only [count_eq] at k
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt k hqr)
theorem exists_cutB (h : Regular L a b D sb sa) {q r : Nat} (hqr : a * b < L * (q * r)) (t : Nat) : ∃ z, CutB D sb sa q r t z := by
  obtain ⟨z, h1, h2, h3⟩ := cut D.b D.a D.b_inj (fun v => sb v = t) (fun s => sa s = t + 1) r q (by
    rw [← cn_comm, Nat.mul_comm]
    refine Nat.lt_of_le_of_lt (sum_le fun v => cn_mono fun s hs => ?_) (few_inv h hqr)
    exact Or.inl ⟨by omega, hs.2.2⟩)
  exact ⟨z, h1, h2, h3⟩
theorem exists_cutA (h : Regular L a b D sb sa) {q r : Nat} (hqr : a * b < L * (q * r)) (t : Nat) : ∃ z, CutA D sb sa q r t z := by
  obtain ⟨z, h1, h2, h3⟩ := cut D.a D.b D.a_inj (fun s => sa s = t) (fun v => sb v = t + 1) q r
    (Nat.lt_of_le_of_lt (sum_le fun v => cn_mono fun s hs => Or.inr ⟨by omega, hs.2.2⟩) (few_inv h hqr))
  exact ⟨z, h1, h2, h3⟩

/-- the sizes of the groups -/
theorem size_a (h : Regular L a b D sb sa) {i x : Nat} (hi : i < 3) (hx : a < L * (x + 1)) : a ≤ cn (fun s => sa s = 2 * i + 1) + x := by
  have k := (h.sizea i hi).2
  have e : count (fun s => ga sa s = i) = cn fun s => sa s = 2 * i + 1 := by
    rw [count_eq]
    exact cn_congr fun s => by have := h.ra s; unfold ga; omega
  rw [e] at k
  refine Nat.not_lt.1 fun g => ?_
  have := Nat.mul_le_mul_left L (by omega : cn (fun s => sa s = 2 * i + 1) + (x + 1) ≤ a)
  rw [Nat.mul_add] at this
  omega
theorem size_b (h : Regular L a b D sb sa) {j x : Nat} (hj : j < 3) (hx : b < L * (x + 1)) : b ≤ cn (fun v => gb sb v = j) + x := by
  have k := (h.sizeb j hj).2
  rw [count_eq] at k
  refine Nat.not_lt.1 fun g => ?_
  have := Nat.mul_le_mul_left L (by omega : cn (fun v => gb sb v = j) + (x + 1) ≤ b)
  rw [Nat.mul_add] at this
  omega

/-- the vertices on the left of a cut -/
theorem CutA.left_b {q r t z : Nat} (h : Regular L a b D sb sa) (C : CutA D sb sa q r t z) {v : Fin n} (hv : sb v + 1 ≤ t) (hs : 10 * q + 9 * a < 10 * cn fun s => sa s = t) : D.b v < z := by
  refine Nat.not_le.1 fun g => ?_
  have k1 := cn_split (fun s => sa s = t) fun s => z ≤ D.a s
  have k2 : cn (fun s => sa s = t ∧ ¬ z ≤ D.a s) ≤ cn fun s => inv D sb sa v s := cn_mono fun s hs => by
    by_cases e : sa s = sb v + 1
    · exact Or.inl ⟨e, by omega⟩
    · have := h.oba v s (by omega)
      omega
  have k3 := h.invb v
  rw [count_eq] at k3
  have := C.1
  omega
theorem CutA.left_a {q r t z : Nat} (h : Regular L a b D sb sa) (C : CutA D sb sa q r t z) {s : Fin m} (hv : sa s + 2 ≤ t) (hs : 10 * q + 9 * a < 10 * cn fun s => sa s = t) : D.a s < z := by
  refine Nat.not_le.1 fun g => ?_
  have k1 : cn (fun s => sa s = t) ≤ cn (fun s => sa s = t ∧ z ≤ D.a s) := cn_mono fun s' hs' => ⟨hs', by have := h.oaa s s' (by omega); omega⟩
  have := C.1
  omega
theorem CutB.left_a {q r t z : Nat} (h : Regular L a b D sb sa) (C : CutB D sb sa q r t z) {s : Fin m} (hv : sa s + 1 ≤ t) (hs : 10 * r + 9 * b < 10 * cn fun v => sb v = t) : D.a s < z := by
  refine Nat.not_le.1 fun g => ?_
  have k1 := cn_split (fun v => sb v = t) fun v => z ≤ D.b v
  have k2 : cn (fun v => sb v = t ∧ ¬ z ≤ D.b v) ≤ cn fun v => inv D sb sa v s := cn_mono fun v hv => by
    by_cases e : sb v = sa s + 1
    · exact Or.inr ⟨e, by omega⟩
    · have := h.oab v s (by omega)
      omega
  have k3 := h.inva s
  rw [count_eq] at k3
  have := C.1
  omega
theorem CutB.left_b {q r t z : Nat} (h : Regular L a b D sb sa) (C : CutB D sb sa q r t z) {v : Fin n} (hv : sb v + 2 ≤ t) (hs : 10 * r + 9 * b < 10 * cn fun v => sb v = t) : D.b v < z := by
  refine Nat.not_le.1 fun g => ?_
  have k1 : cn (fun v => sb v = t) ≤ cn (fun v => sb v = t ∧ z ≤ D.b v) := cn_mono fun v' hv' => ⟨hv', by have := h.obb v v' (by omega); omega⟩
  have := C.1
  omega
/-- the vertices on the right of a cut -/
theorem CutA.right_b {q r t z : Nat} (h : Regular L a b D sb sa) (C : CutA D sb sa q r t z) {v : Fin n} (hv : t + 2 ≤ sb v) : z ≤ D.b v := by
  rcases C.2.2 with e | ⟨s, hs, e⟩
  · omega
  · have := h.oab v s (by omega); omega
theorem CutA.right_a {q r t z : Nat} (h : Regular L a b D sb sa) (C : CutA D sb sa q r t z) {s : Fin m} (hv : t + 2 ≤ sa s) : z ≤ D.a s := by
  rcases C.2.2 with e | ⟨s', hs, e⟩
  · omega
  · have := h.oaa s' s (by omega); omega
theorem CutB.right_a {q r t z : Nat} (h : Regular L a b D sb sa) (C : CutB D sb sa q r t z) {s : Fin m} (hv : t + 2 ≤ sa s) : z ≤ D.a s := by
  rcases C.2.2 with e | ⟨v, hs, e⟩
  · omega
  · have := h.oba v s (by omega); omega
theorem CutB.right_b {q r t z : Nat} (h : Regular L a b D sb sa) (C : CutB D sb sa q r t z) {v : Fin n} (hv : t + 2 ≤ sb v) : z ≤ D.b v := by
  rcases C.2.2 with e | ⟨v', hs, e⟩
  · omega
  · have := h.obb v' v (by omega); omega

/-! ## The number of the arc -/
theorem sum6 (F : Fin 6 → Nat) : sumFin 6 F = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 := by
  have e : sumFin 6 F = F 0 + (F 1 + (F 2 + (F 3 + (F 4 + (F 5 + 0))))) := rfl
  omega
theorem bit (z x : Nat) : (if z ≤ x then 1 else 0) = 1 ∧ z ≤ x ∨ (if z ≤ x then 1 else 0) = 0 ∧ x < z := by split <;> omega
/-- the six positions -/
def six (z0 z1 z2 z3 z4 z5 : Nat) : Fin 6 → Nat
  | 0 => z0 | 1 => z1 | 2 => z2 | 3 => z3 | 4 => z4 | 5 => z5
theorem arc_six (z0 z1 z2 z3 z4 z5 r x : Nat) : arc (six z0 z1 z2 z3 z4 z5) r x =
    (r + ((if z0 ≤ x then 1 else 0) + (if z1 ≤ x then 1 else 0) + (if z2 ≤ x then 1 else 0) + (if z3 ≤ x then 1 else 0) + (if z4 ≤ x then 1 else 0) + (if z5 ≤ x then 1 else 0))) % 6 := by
  unfold arc; rw [sum6]; rfl

/-- **Six arcs for a drawing that is close to the construction.** Every vertex lies in the arc of its group or in one of the two neighbouring arcs, and only few vertices do not lie in the arc of their group. -/
theorem Regular.arcs (h : Regular L a b D sb sa) {q r : Nat} (hqr : a * b < L * (q * r)) (ha : ∀ i, i < 3 → 10 * q + 9 * a < 10 * cn fun s => sa s = 2 * i + 1) (hb : ∀ j, j < 3 → 10 * r + 9 * b < 10 * cn fun v => gb sb v = j) :
    ∃ c : Fin 6 → Nat, (∀ s, (arc c 5 (D.a s) + 1 = sa s ∨ arc c 5 (D.a s) % 2 = 1)) ∧ (∀ v, (arc c 5 (D.b v) = (sb v + 5) % 6 ∨ arc c 5 (D.b v) % 2 = 0)) ∧
      (∀ i, i < 3 → cn (fun s => sa s = 2 * i + 1 ∧ arc c 5 (D.a s) % 2 = 1) ≤ 2 * q) ∧ ∀ j, j < 3 → cn (fun v => gb sb v = j ∧ arc c 5 (D.b v) % 2 = 0) ≤ 2 * r := by
  obtain ⟨z0, C0⟩ := exists_cutB h hqr 0
  obtain ⟨z1, C1⟩ := exists_cutA h hqr 1
  obtain ⟨z2, C2⟩ := exists_cutB h hqr 2
  obtain ⟨z3, C3⟩ := exists_cutA h hqr 3
  obtain ⟨z4, C4⟩ := exists_cutB h hqr 4
  obtain ⟨z5, C5⟩ := exists_cutA h hqr 5
  have s1 := ha 0 (by decide)
  have s3 := ha 1 (by decide)
  have s5 := ha 2 (by decide)
  have s2 : 10 * r + 9 * b < 10 * cn fun v => sb v = 2 := Nat.lt_of_lt_of_le (hb 1 (by decide)) (Nat.mul_le_mul_left 10 (cn_mono fun v hv => by have := h.rb v; unfold gb at hv; omega))
  have s4 : 10 * r + 9 * b < 10 * cn fun v => sb v = 4 := Nat.lt_of_lt_of_le (hb 2 (by decide)) (Nat.mul_le_mul_left 10 (cn_mono fun v hv => by have := h.rb v; unfold gb at hv; omega))
  -- the vertices of the first part
  have A : ∀ s, (sa s = 1 ∧ D.a s < z2 ∧ D.a s < z3 ∧ D.a s < z4 ∧ D.a s < z5) ∨ (sa s = 3 ∧ z0 ≤ D.a s ∧ z1 ≤ D.a s ∧ D.a s < z4 ∧ D.a s < z5) ∨
      (sa s = 5 ∧ z0 ≤ D.a s ∧ z1 ≤ D.a s ∧ z2 ≤ D.a s ∧ z3 ≤ D.a s) := fun s => by
    rcases h.ra s with e | e | e
    · exact Or.inl ⟨e, C2.left_a h (by omega) s2, C3.left_a h (by omega) s3, C4.left_a h (by omega) s4, C5.left_a h (by omega) s5⟩
    · exact Or.inr (Or.inl ⟨e, C0.right_a h (by omega), C1.right_a h (by omega), C4.left_a h (by omega) s4, C5.left_a h (by omega) s5⟩)
    · exact Or.inr (Or.inr ⟨e, C0.right_a h (by omega), C1.right_a h (by omega), C2.right_a h (by omega), C3.right_a h (by omega)⟩)
  -- the vertices of the second part
  have B : ∀ v, (sb v = 0 ∧ D.b v < z1 ∧ D.b v < z2 ∧ D.b v < z3 ∧ D.b v < z4 ∧ D.b v < z5) ∨ (sb v = 2 ∧ z0 ≤ D.b v ∧ D.b v < z3 ∧ D.b v < z4 ∧ D.b v < z5) ∨
      (sb v = 4 ∧ z0 ≤ D.b v ∧ z1 ≤ D.b v ∧ z2 ≤ D.b v ∧ D.b v < z5) ∨ (sb v = 6 ∧ z0 ≤ D.b v ∧ z1 ≤ D.b v ∧ z2 ≤ D.b v ∧ z3 ≤ D.b v ∧ z4 ≤ D.b v) := fun v => by
    rcases h.rb v with e | e | e | e
    · exact Or.inl ⟨e, C1.left_b h (by omega) s1, C2.left_b h (by omega) s2, C3.left_b h (by omega) s3, C4.left_b h (by omega) s4, C5.left_b h (by omega) s5⟩
    · exact Or.inr (Or.inl ⟨e, C0.right_b h (by omega), C3.left_b h (by omega) s3, C4.left_b h (by omega) s4, C5.left_b h (by omega) s5⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨e, C0.right_b h (by omega), C1.right_b h (by omega), C2.right_b h (by omega), C5.left_b h (by omega) s5⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨e, C0.right_b h (by omega), C1.right_b h (by omega), C2.right_b h (by omega), C3.right_b h (by omega), C4.right_b h (by omega)⟩))
  -- the numbers of the arcs
  have A' : ∀ s, (arc (six z0 z1 z2 z3 z4 z5) 5 (D.a s) + 1 = sa s ∨ arc (six z0 z1 z2 z3 z4 z5) 5 (D.a s) % 2 = 1 ∧
      ((sa s = 1 ∧ (D.a s < z0 ∨ z1 ≤ D.a s)) ∨ (sa s = 3 ∧ (D.a s < z2 ∨ z3 ≤ D.a s)) ∨ (sa s = 5 ∧ (D.a s < z4 ∨ z5 ≤ D.a s)))) := fun s => by
    rw [arc_six]
    have k0 := bit z0 (D.a s); have k1 := bit z1 (D.a s); have k2 := bit z2 (D.a s); have k3 := bit z3 (D.a s); have k4 := bit z4 (D.a s); have k5 := bit z5 (D.a s)
    rcases A s with k | k | k <;> omega
  have B' : ∀ v, (arc (six z0 z1 z2 z3 z4 z5) 5 (D.b v) = (sb v + 5) % 6 ∨ arc (six z0 z1 z2 z3 z4 z5) 5 (D.b v) % 2 = 0 ∧
      ((sb v = 0 ∧ z0 ≤ D.b v) ∨ (sb v = 2 ∧ (D.b v < z1 ∨ z2 ≤ D.b v)) ∨ (sb v = 4 ∧ (D.b v < z3 ∨ z4 ≤ D.b v)) ∨ (sb v = 6 ∧ D.b v < z5))) := fun v => by
    rw [arc_six]
    have k0 := bit z0 (D.b v); have k1 := bit z1 (D.b v); have k2 := bit z2 (D.b v); have k3 := bit z3 (D.b v); have k4 := bit z4 (D.b v); have k5 := bit z5 (D.b v)
    rcases B v with k | k | k | k <;> omega
  refine ⟨six z0 z1 z2 z3 z4 z5, fun s => (A' s).imp id And.left, fun v => (B' v).imp id And.left, fun i hi => ?_, fun j hj => ?_⟩
  · have go : ∀ t z z', CutB D sb sa q r t z → CutA D sb sa q r (t + 1) z' → cn (fun s => sa s = t + 1 ∧ (D.a s < z ∨ z' ≤ D.a s)) ≤ 2 * q := fun t z z' C C' => by
      have k := cn_or (fun s => sa s = t + 1 ∧ D.a s < z) (fun s => sa s = t + 1 ∧ z' ≤ D.a s)
      have k1 := C.2.1
      have k2 := C'.1
      exact Nat.le_trans (cn_mono fun s hs => by rcases hs.2 with g | g; exact Or.inl ⟨hs.1, g⟩; exact Or.inr ⟨hs.1, g⟩) (Nat.le_trans k (by omega))
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi' with rfl | rfl | rfl
    · exact Nat.le_trans (cn_mono fun s hs => ⟨by omega, by have := A' s; omega⟩) (go 0 z0 z1 C0 C1)
    · exact Nat.le_trans (cn_mono fun s hs => ⟨by omega, by have := A' s; omega⟩) (go 2 z2 z3 C2 C3)
    · exact Nat.le_trans (cn_mono fun s hs => ⟨by omega, by have := A' s; omega⟩) (go 4 z4 z5 C4 C5)
  · have go : ∀ t t' z z', CutA D sb sa q r t z → CutB D sb sa q r t' z' → cn (fun v => sb v = t + 1 ∧ D.b v < z ∨ sb v = t' ∧ z' ≤ D.b v) ≤ 2 * r := fun t t' z z' C C' => by
      have k := cn_or (fun v => sb v = t + 1 ∧ D.b v < z) (fun v => sb v = t' ∧ z' ≤ D.b v)
      have k1 := C.2.1
      have k2 := C'.1
      omega
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj' with rfl | rfl | rfl
    · exact Nat.le_trans (cn_mono fun v hv => by have := B' v; have := h.rb v; unfold gb at hv; omega) (go 5 0 z5 z0 C5 C0)
    · exact Nat.le_trans (cn_mono fun v hv => by have := B' v; have := h.rb v; unfold gb at hv; omega) (go 1 2 z1 z2 C1 C2)
    · exact Nat.le_trans (cn_mono fun v hv => by have := B' v; have := h.rb v; unfold gb at hv; omega) (go 3 4 z3 z4 C3 C4)
end

/-! ## Back to the given drawing -/
/-- after a rotation of the circle there are six other positions for the same arcs -/
theorem arc_turn {Z z : Nat} (hz : z < Z) (c : Fin 6 → Nat) (r : Nat) : ∃ (c' : Fin 6 → Nat) (r' : Nat), ∀ x, x < Z → arc c' r' x = arc c r (turn Z z x) := by
  refine ⟨fun t => if min (c t) Z + z < Z then min (c t) Z + z else min (c t) Z + z - Z, r + 5 * sumFin 6 fun t => if min (c t) Z + z < Z then 0 else 1, fun x hx => ?_⟩
  have key : ∀ t, (if (if min (c t) Z + z < Z then min (c t) Z + z else min (c t) Z + z - Z) ≤ x then 1 else 0) + (if x < z then 1 else 0) =
      (if c t ≤ turn Z z x then 1 else 0) + (if min (c t) Z + z < Z then 0 else 1) := fun t => by
    unfold turn
    rcases Nat.le_total (c t) Z with e | e
    · rw [Nat.min_eq_left e]; repeat' split
      all_goals omega
    · rw [Nat.min_eq_right e]; repeat' split
      all_goals omega
  have k := sumFin_congr (n := 6) key
  rw [sumFin_add, sumFin_add, sum_const] at k
  unfold arc; dsimp only
  omega
/-- numbers for the sizes of the arcs -/
theorem size_num {K m a x C : Nat} (hx : 100 * (K + 1) * x ≤ a) (hK : 100 * (K + 1) ≤ a) (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 2) (h : a ≤ C + 3 * x + 2) : K * m ≤ 3 * K * C + 3 * m := by
  have h1 := Nat.mul_le_mul_left K hm
  have h2 := Nat.mul_le_mul_left K h
  have e1 : K * (3 * a) = 3 * (K * a) := Nat.mul_left_comm _ _ _
  have e2 : K * (C + 3 * x + 2) = K * C + 3 * (K * x) + 2 * K := by grind
  have e3 : 100 * (K + 1) * x = 100 * (K * x) + 100 * x := by grind
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at hx
  rw [Nat.mul_assoc]; omega
end BookCrossing.Struct

namespace BookCrossing
open BookCrossing.Struct BookCrossing.Stable BookCrossing.Num BookCrossing.Flag

/-- **Stability:** the drawing of de Klerk, Pasechnik and Salazar is essentially the only one that is asymptotically optimal. For every `T` there is an `N` such that for all `m, n ≥ N` and every 3-page drawing of `K_{m,n}`
with at most `(1 + 1 / N) m² n² / 36` crossings the circle can be divided into six arcs with the following properties. Let `A_i` consist of the vertices of the first part in the arc `2 i`, and `B_j` of the vertices of the second part in the arc `2 j + 1`.
Every `A_i` has at least `(1/3 - 1/T) m` elements, and every `B_j` has at least `(1/3 - 1/T) n` elements. If the pages are renamed suitably (by `s`), then all but at most `m n / T` edges between `A_i` and `B_j` are on page `i + j` (modulo 3). -/
theorem almost_optimal_Kmn (T : Nat) : ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → ∀ D : BookDrawing m n 3, 36 * N * crossings D ≤ (N + 1) * (m * m * (n * n)) →
    ∃ (c : Fin 6 → Nat) (r : Nat) (s : Fin 3 → Fin 3), (∀ x y, s x = s y → x = y) ∧
      (∀ j : Fin 3, T * m ≤ 3 * T * sumFin m (fun i => if arc c r (D.a i) = 2 * j then 1 else 0) + 3 * m ∧
        T * n ≤ 3 * T * sumFin n (fun p => if arc c r (D.b p) = 2 * j + 1 then 1 else 0) + 3 * n) ∧
      T * sumFin m (fun i => sumFin n fun p => if arc c r (D.a i) % 2 = 0 ∧ arc c r (D.b p) % 2 = 1 ∧ (s (D.page i p)).val ≠ (arc c r (D.a i) / 2 + arc c r (D.b p) / 2) % 3 then 1 else 0) ≤ m * n := by
  obtain ⟨M, hM⟩ : ∃ M, M = 100 * (T + 1) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ := exists_regular_sparse (M * M)
  refine ⟨3 * N + 3 * M + 1, fun m n hm hn D hD => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (m + 2) / 3 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (n + 2) / 3 := ⟨_, rfl⟩
  obtain ⟨D', sb, sa, ⟨p, q, z, hp, hq, hpq, hz, rfl⟩, R⟩ := hN m n a b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) D (Sparse.mono hD (by omega))
  -- the sizes of the groups
  have xa := Nat.lt_mul_div_succ a (by omega : 0 < M)
  have xb := Nat.lt_mul_div_succ b (by omega : 0 < M)
  have ya := Nat.mul_div_le a M
  have yb := Nat.mul_div_le b M
  have za := Nat.mul_le_mul_right (a / M) (by omega : 100 ≤ M)
  have zb := Nat.mul_le_mul_right (b / M) (by omega : 100 ≤ M)
  have ML : ∀ x, M * x ≤ M * M * x := fun x => by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  have Sa : ∀ i, i < 3 → a ≤ cn (fun s => sa s = 2 * i + 1) + a / M := fun i hi => size_a R hi (Nat.lt_of_lt_of_le xa (ML _))
  have Sb : ∀ j, j < 3 → b ≤ cn (fun v => gb sb v = j) + b / M := fun j hj => size_b R hj (Nat.lt_of_lt_of_le xb (ML _))
  -- the arcs
  obtain ⟨c', A1, B1, A2, B2⟩ := Regular.arcs R (q := a / M + 1) (r := b / M + 1) (by
    have k := Nat.mul_lt_mul'' xa xb
    have e : M * (a / M + 1) * (M * (b / M + 1)) = M * M * ((a / M + 1) * (b / M + 1)) := by grind
    rw [e] at k; exact k) (fun i hi => by have := Sa i hi; omega) (fun j hj => by have := Sb j hj; omega)
  obtain ⟨c, r, hc⟩ := arc_turn hz c' 5
  have Ea : ∀ s, arc c r (D.a s) = arc c' 5 ((rotate (paged D p q) z hz).a s) := fun s => hc _ (a_lt_big (paged D p q) s)
  have Eb : ∀ v, arc c r (D.b v) = arc c' 5 ((rotate (paged D p q) z hz).b v) := fun v => hc _ (b_lt_big (paged D p q) v)
  simp only [← Ea] at A1 A2
  simp only [← Eb] at B1 B2
  refine ⟨c, r, fun x => ⟨(rn p q x.val + 2) % 3, Nat.mod_lt _ (by decide)⟩, fun x y h => ?_, fun j => ⟨?_, ?_⟩, ?_⟩
  · have hx := rn_lt p q x.val
    have hy := rn_lt p q y.val
    have := Fin.ext_iff.1 h
    exact Fin.ext ((rn_inj hp hq hpq x.isLt y.isLt).1 (by dsimp only at this; omega))
  · have hj := j.isLt
    refine size_num (a := a) (x := a / M) (by rw [← hM]; exact ya) (by omega) (by omega) (by omega) ?_
    rw [← count, count_eq]
    have k1 := Sa j.val hj
    have k2 := A2 j.val hj
    have k3 := cn_split (fun s => sa s = 2 * j.val + 1) fun s => arc c r (D.a s) % 2 = 1
    have k4 : cn (fun s => sa s = 2 * j.val + 1 ∧ ¬ arc c r (D.a s) % 2 = 1) ≤ cn fun s => arc c r (D.a s) = 2 * j.val := cn_mono fun s hs => by have := A1 s; omega
    omega
  · have hj := j.isLt
    refine size_num (a := b) (x := b / M) (by rw [← hM]; exact yb) (by omega) (by omega) (by omega) ?_
    rw [← count, count_eq]
    have k1 := Sb ((j.val + 1) % 3) (Nat.mod_lt _ (by decide))
    have k2 := B2 ((j.val + 1) % 3) (Nat.mod_lt _ (by decide))
    have k3 := cn_split (fun v => gb sb v = (j.val + 1) % 3) fun v => arc c r (D.b v) % 2 = 0
    have k4 : cn (fun v => gb sb v = (j.val + 1) % 3 ∧ ¬ arc c r (D.b v) % 2 = 0) ≤ cn fun v => arc c r (D.b v) = 2 * j.val + 1 := cn_mono fun v hv => by
      have := B1 v
      have := R.rb v
      unfold gb at hv
      omega
    omega
  · -- the edges on other pages
    refine Nat.le_trans (Nat.mul_le_mul (?_ : T ≤ M * M) (?_ : _ ≤ sumFin n fun v => count fun s => off (rotate (paged D p q) z hz) sb sa v s ≠ 0)) (Nat.le_trans R.total (Nat.mul_le_mul (by omega) (by omega)))
    · exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_left M (by omega))
    rw [sumFin_comm]
    refine sum_le fun v => ?_
    rw [← count, count_eq, count_eq]
    refine cn_mono fun i hi h0 => hi.2.2 ?_
    have a1 := A1 i
    have b1 := B1 v
    have ra := R.ra i
    have rb := R.rb v
    have e : ((rotate (paged D p q) z hz).page i v).val = rn p q (D.page i v).val := rfl
    unfold off ga gb at h0
    rw [e] at h0
    show (rn p q (D.page i v).val + 2) % 3 = _
    omega
end BookCrossing
