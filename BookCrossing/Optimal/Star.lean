import BookCrossing.Flag.BlowUp
/-!
# One vertex against the normal drawing

Fix a vertex `q` and go around the circle, starting at `q`.
In the normal drawing we meet the groups `W₀ S₀ W₁ S₁ W₂ S₂ W₃ S₃`. Here the `S_j` are the groups of the other part of `K_{m,n}`, and `W₀`, `W₃` are the two halves of the group of `q`.
The group `S₃` contains the vertices that belong to `S₀` but lie on the wrong side of `q`.
`cost` is the number of crossings on the edges at `q`.
-/
namespace BookCrossing.Stable.Star
open BookCrossing

/-- `1` if `p` holds, otherwise `0` -/
noncomputable def ic (p : Prop) : Int := by classical exact if p then 1 else 0
theorem ic_true {p : Prop} (h : p) : ic p = 1 := by unfold ic; exact ite_eq_left h
theorem ic_false {p : Prop} (h : ¬ p) : ic p = 0 := by unfold ic; exact ite_eq_right h
theorem ic_or (p : Prop) : (p ∧ ic p = 1) ∨ (¬ p ∧ ic p = 0) := by
  rcases Classical.em p with h | h
  · exact Or.inl ⟨h, ic_true h⟩
  · exact Or.inr ⟨h, ic_false h⟩
theorem ic_nonneg (p : Prop) : 0 ≤ ic p := by rcases ic_or p with h | h <;> omega
theorem ic_le (p : Prop) : ic p ≤ 1 := by rcases ic_or p with h | h <;> omega
theorem ic_mono {p q : Prop} (h : p → q) : ic p ≤ ic q := by
  rcases ic_or p with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2, ic_true (h h1)]; exact Int.le_refl 1
  · rw [h2]; exact ic_nonneg q
theorem ic_congr {p q : Prop} (h : p ↔ q) : ic p = ic q := by rw [propext h]

theorem ic_mul (p q : Prop) : ic p * ic q = ic (p ∧ q) := by
  rcases ic_or p with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2, Int.one_mul]; exact ic_congr ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩
  · rw [h2, Int.zero_mul, ic_false fun h => h1 h.1]
/-- four disjoint cases -/
theorem four_le {p1 p2 p3 p4 q : Prop} (h : p1 ∨ p2 ∨ p3 ∨ p4 → q) (h' : ¬ (p1 ∧ p2) ∧ ¬ (p1 ∧ p3) ∧ ¬ (p1 ∧ p4) ∧ ¬ (p2 ∧ p3) ∧ ¬ (p2 ∧ p4) ∧ ¬ (p3 ∧ p4)) :
    ic p1 + ic p2 + ic p3 + ic p4 ≤ ic q := by
  obtain ⟨a, b, c, d, e, f⟩ := h'
  have hq := ic_nonneg q
  rcases ic_or p1 with ⟨h1, e1⟩ | ⟨h1, e1⟩
  · rw [ic_true (h (Or.inl h1)), e1, ic_false fun h => a ⟨h1, h⟩, ic_false fun h => b ⟨h1, h⟩, ic_false fun h => c ⟨h1, h⟩]; omega
  rcases ic_or p2 with ⟨h2, e2⟩ | ⟨h2, e2⟩
  · rw [ic_true (h (Or.inr (Or.inl h2))), e1, e2, ic_false fun h => d ⟨h2, h⟩, ic_false fun h => e ⟨h2, h⟩]; omega
  rcases ic_or p3 with ⟨h3, e3⟩ | ⟨h3, e3⟩
  · rw [ic_true (h (Or.inr (Or.inr (Or.inl h3)))), e1, e2, e3, ic_false fun h => f ⟨h3, h⟩]; omega
  rcases ic_or p4 with ⟨h4, e4⟩ | ⟨h4, e4⟩
  · rw [ic_true (h (Or.inr (Or.inr (Or.inr h4)))), e1, e2, e3, e4]; omega
  · rw [e1, e2, e3, e4]; omega

/-- `∑ i : Fin n, F i` -/
def Su {n : Nat} (F : Fin n → Int) : Int := lsum F (List.finRange n)
section
variable {m n : Nat}
theorem Su_ext {F G : Fin n → Int} (h : ∀ a, F a = G a) : Su F = Su G := lsum_ext h _
theorem Su_mono {F G : Fin n → Int} (h : ∀ a, F a ≤ G a) : Su F ≤ Su G := lsum_mono fun a _ => h a
theorem Su_add (F G : Fin n → Int) : Su (fun a => F a + G a) = Su F + Su G := lsum_add F G _
theorem Su_smul (c : Int) (F : Fin n → Int) : Su (fun a => c * F a) = c * Su F := lsum_smul c F _
theorem Su_smul_right (c : Int) (F : Fin n → Int) : Su (fun a => F a * c) = Su F * c := lsum_smul_right c F _
theorem Su_const (c : Int) : Su (fun _ : Fin n => c) = c * n := by unfold Su; rw [lsum_const, List.length_finRange]
theorem Su_zero : Su (fun _ : Fin n => (0 : Int)) = 0 := by rw [Su_const, Int.zero_mul]
theorem Su_nonneg {F : Fin n → Int} (h : ∀ a, 0 ≤ F a) : 0 ≤ Su F := by rw [← Su_zero (n := n)]; exact Su_mono h
theorem Su_comm (F : Fin m → Fin n → Int) : Su (fun a => Su (F a)) = Su fun b => Su fun a => F a b := lsum_comm F _ _
theorem Su_mul (u : Fin m → Int) (v : Fin n → Int) : Su (fun a => Su fun b => u a * v b) = Su u * Su v := by
  rw [Su_ext fun a => Su_smul (u a) v, Su_smul_right]
theorem Su_one (i : Fin n) : Su (fun j => ic (i = j)) = 1 := by
  refine Eq.trans (Su_ext fun j => ?_) (Flag.lsum_fin i 1)
  by_cases h : i = j
  · rw [ic_true h, ite_eq_left h]
  · rw [ic_false h, ite_eq_right h]
/-- lower bound for a double sum by products -/
theorem prod4 (P : Fin m → Fin n → Int) (f1 f2 f3 f4 : Fin m → Int) (g1 g2 g3 g4 : Fin n → Int)
    (h : ∀ t w, f1 t * g1 w + f2 t * g2 w + f3 t * g3 w + f4 t * g4 w ≤ P t w) :
    Su f1 * Su g1 + Su f2 * Su g2 + Su f3 * Su g3 + Su f4 * Su g4 ≤ Su fun t => Su fun w => P t w := by
  have := Su_mono fun t => Su_mono (h t)
  simp only [Su_add, Su_mul] at this
  exact this
end

/-- the vertices around `q`: positions, groups `0, …, 3` (`4` for `q` itself), and pages relative to `q` -/
structure Data (M N : Nat) where
  ps : Fin M → Nat
  pw : Fin N → Nat
  y : Fin M → Nat
  z : Fin N → Nat
  d : Fin M → Nat
  c : Fin N → Fin M → Nat
  hy : ∀ s, y s ≤ 3
  hz : ∀ w, z w ≤ 4
  hd : ∀ s, d s < 3
  inj : ∀ s t, ps s = ps t → s = t
  ord : ∀ s t, y s < y t → ps s < ps t


namespace Data
variable {M N : Nat} (X : Data M N)

/-- the edge between `w` and `t` crosses the edge between `q` and `s` -/
def Cr (s t : Fin M) (w : Fin N) : Prop := X.c w t = X.d s ∧ (X.pw w < X.ps s ∧ X.ps s < X.ps t ∨ X.ps t < X.ps s ∧ X.ps s < X.pw w)
noncomputable def cost : Int := Su fun s => Su fun t => Su fun w => ic (X.Cr s t w)
/-- the same in the normal drawing -/
def Tm (s t : Fin M) (w : Fin N) : Prop := X.z w < 4 ∧ (X.z w + X.y t) % 3 = X.d s ∧ (X.z w ≤ X.y s ∧ X.ps s < X.ps t ∨ X.y s < X.z w ∧ X.ps t < X.ps s)
/-- wrong page -/
def E1 (w : Fin N) (t : Fin M) : Prop := X.z w < 4 ∧ X.c w t ≠ (X.z w + X.y t) % 3
/-- wrong order -/
def E2 (w : Fin N) (s : Fin M) : Prop := X.z w < 4 ∧ ¬ ((X.z w ≤ X.y s → X.pw w < X.ps s) ∧ (X.y s < X.z w → X.ps s < X.pw w))
theorem pointwise (s t : Fin M) (w : Fin N) : ic (X.Tm s t w) ≤ ic (X.Cr s t w) + (ic (X.E1 w t) + ic (X.E2 w s)) := by
  rcases ic_or (X.E1 w t) with ⟨h1, e1⟩ | ⟨h1, e1⟩
  · have := ic_le (X.Tm s t w); have := ic_nonneg (X.Cr s t w); have := ic_nonneg (X.E2 w s); omega
  rcases ic_or (X.E2 w s) with ⟨h2, e2⟩ | ⟨h2, e2⟩
  · have := ic_le (X.Tm s t w); have := ic_nonneg (X.Cr s t w); omega
  rw [e1, e2, Int.add_zero, Int.add_zero]
  refine ic_mono fun ⟨a, b, c⟩ => ?_
  have h3 : X.c w t = (X.z w + X.y t) % 3 := Classical.byContradiction fun h => h1 ⟨a, h⟩
  have h4 := Classical.byContradiction fun h => h2 ⟨a, h⟩
  refine ⟨h3.trans b, ?_⟩
  rcases c with ⟨c, c'⟩ | ⟨c, c'⟩
  · exact Or.inl ⟨h4.1 c, c'⟩
  · exact Or.inr ⟨c', h4.2 c⟩

/-- numbers of errors -/
noncomputable def n1 : Int := Su fun w => Su fun t => ic (X.E1 w t)
noncomputable def n2 : Int := Su fun w => Su fun s => ic (X.E2 w s)
theorem cost_ge : (Su fun s => Su fun t => Su fun w => ic (X.Tm s t w)) ≤ X.cost + (X.n1 * M + X.n2 * M) := by
  have h := Su_mono fun s => Su_mono fun t => Su_mono fun w => X.pointwise s t w
  simp only [Su_add] at h
  have e1 : (Su fun _ : Fin M => Su fun t => Su fun w => ic (X.E1 w t)) = X.n1 * M := by rw [Su_const, n1, Su_comm]
  have e2 : (Su fun s => Su fun _ : Fin M => Su fun w => ic (X.E2 w s)) = X.n2 * M := by
    rw [Su_ext fun s => Su_const _, Su_smul_right, n2, Su_comm]
  rw [e1, e2] at h
  exact h

/-- sizes of the groups -/
noncomputable def A (j : Nat) : Int := Su fun s => ic (X.y s = j)
noncomputable def B (j : Nat) : Int := Su fun w => ic (X.z w = j)
/-- number of vertices of the same group before and after `s` -/
noncomputable def bef (s : Fin M) : Int := Su fun t => ic (X.y t = X.y s ∧ X.ps t < X.ps s)
noncomputable def aft (s : Fin M) : Int := Su fun t => ic (X.y t = X.y s ∧ X.ps s < X.ps t)
noncomputable def row (s : Fin M) : Int := Su fun t => Su fun w => ic (X.Tm s t w)

theorem A9 : (Su fun t => ic (X.y t = 9)) = 0 := (Su_ext fun t => ic_false (by have := X.hy t; omega)).trans Su_zero

macro "row_tac " X:term:max s:term:max t:term:max w:term:max : tactic => `(tactic| (
  have o1 := ($X).ord $s $t
  have o2 := ($X).ord $t $s
  have y1 := ($X).hy $t
  have z1 := ($X).hz $w
  simp only [ic_mul]
  refine four_le (fun h => ?_) ?_
  · unfold Data.Tm
    omega
  · omega))

section
variable (s : Fin M)
theorem row00 (h : X.y s = 0) (e : X.d s = 0) : X.aft s * X.B 0 + X.bef s * X.B 3 + X.A 3 * X.B 0 ≤ X.row s := by
  have := prod4 (fun t w => ic (X.Tm s t w)) (fun t => ic (X.y t = X.y s ∧ X.ps s < X.ps t)) (fun t => ic (X.y t = X.y s ∧ X.ps t < X.ps s)) (fun t => ic (X.y t = 3)) (fun t => ic (X.y t = 9)) (fun w => ic (X.z w = 0)) (fun w => ic (X.z w = 3)) (fun w => ic (X.z w = 0)) (fun w => ic (X.z w = 9)) fun t w => by row_tac X s t w
  simp only [A9 X, Int.zero_mul, Int.add_zero] at this
  exact this
theorem row01 (h : X.y s = 0) (e : X.d s = 1) : X.bef s * X.B 1 + X.A 1 * X.B 0 ≤ X.row s := by
  have := prod4 (fun t w => ic (X.Tm s t w)) (fun t => ic (X.y t = X.y s ∧ X.ps t < X.ps s)) (fun t => ic (X.y t = 1)) (fun t => ic (X.y t = 9)) (fun t => ic (X.y t = 9)) (fun w => ic (X.z w = 1)) (fun w => ic (X.z w = 0)) (fun w => ic (X.z w = 9)) (fun w => ic (X.z w = 9)) fun t w => by row_tac X s t w
  simp only [A9 X, Int.zero_mul, Int.add_zero] at this
  exact this
theorem row02 (h : X.y s = 0) (e : X.d s = 2) : X.bef s * X.B 2 + X.A 2 * X.B 0 ≤ X.row s := by
  have := prod4 (fun t w => ic (X.Tm s t w)) (fun t => ic (X.y t = X.y s ∧ X.ps t < X.ps s)) (fun t => ic (X.y t = 2)) (fun t => ic (X.y t = 9)) (fun t => ic (X.y t = 9)) (fun w => ic (X.z w = 2)) (fun w => ic (X.z w = 0)) (fun w => ic (X.z w = 9)) (fun w => ic (X.z w = 9)) fun t w => by row_tac X s t w
  simp only [A9 X, Int.zero_mul, Int.add_zero] at this
  exact this
theorem row10 (h : X.y s = 1) (e : X.d s = 0) : X.A 0 * X.B 3 + X.bef s * X.B 2 + X.A 2 * X.B 1 + X.A 3 * X.B 0 ≤ X.row s := by
  have := prod4 (fun t w => ic (X.Tm s t w)) (fun t => ic (X.y t = 0)) (fun t => ic (X.y t = X.y s ∧ X.ps t < X.ps s)) (fun t => ic (X.y t = 2)) (fun t => ic (X.y t = 3)) (fun w => ic (X.z w = 3)) (fun w => ic (X.z w = 2)) (fun w => ic (X.z w = 1)) (fun w => ic (X.z w = 0)) fun t w => by row_tac X s t w
  exact this
theorem row11 (h : X.y s = 1) (e : X.d s = 1) : X.aft s * X.B 0 + X.bef s * X.B 3 + X.A 3 * X.B 1 ≤ X.row s := by
  have := prod4 (fun t w => ic (X.Tm s t w)) (fun t => ic (X.y t = X.y s ∧ X.ps s < X.ps t)) (fun t => ic (X.y t = X.y s ∧ X.ps t < X.ps s)) (fun t => ic (X.y t = 3)) (fun t => ic (X.y t = 9)) (fun w => ic (X.z w = 0)) (fun w => ic (X.z w = 3)) (fun w => ic (X.z w = 1)) (fun w => ic (X.z w = 9)) fun t w => by row_tac X s t w
  simp only [A9 X, Int.zero_mul, Int.add_zero] at this
  exact this
theorem row12 (h : X.y s = 1) (e : X.d s = 2) : X.A 0 * X.B 2 + X.aft s * X.B 1 + X.A 2 * X.B 0 ≤ X.row s := by
  have := prod4 (fun t w => ic (X.Tm s t w)) (fun t => ic (X.y t = 0)) (fun t => ic (X.y t = X.y s ∧ X.ps s < X.ps t)) (fun t => ic (X.y t = 2)) (fun t => ic (X.y t = 9)) (fun w => ic (X.z w = 2)) (fun w => ic (X.z w = 1)) (fun w => ic (X.z w = 0)) (fun w => ic (X.z w = 9)) fun t w => by row_tac X s t w
  simp only [A9 X, Int.zero_mul, Int.add_zero] at this
  exact this
theorem row20 (h : X.y s = 2) (e : X.d s = 0) : X.A 0 * X.B 3 + X.aft s * X.B 1 + X.A 3 * X.B 0 ≤ X.row s := by
  have := prod4 (fun t w => ic (X.Tm s t w)) (fun t => ic (X.y t = 0)) (fun t => ic (X.y t = X.y s ∧ X.ps s < X.ps t)) (fun t => ic (X.y t = 3)) (fun t => ic (X.y t = 9)) (fun w => ic (X.z w = 3)) (fun w => ic (X.z w = 1)) (fun w => ic (X.z w = 0)) (fun w => ic (X.z w = 9)) fun t w => by row_tac X s t w
  simp only [A9 X, Int.zero_mul, Int.add_zero] at this
  exact this
theorem row21 (h : X.y s = 2) (e : X.d s = 1) : X.A 1 * X.B 3 + X.aft s * X.B 2 + X.A 3 * X.B 1 ≤ X.row s := by
  have := prod4 (fun t w => ic (X.Tm s t w)) (fun t => ic (X.y t = 1)) (fun t => ic (X.y t = X.y s ∧ X.ps s < X.ps t)) (fun t => ic (X.y t = 3)) (fun t => ic (X.y t = 9)) (fun w => ic (X.z w = 3)) (fun w => ic (X.z w = 2)) (fun w => ic (X.z w = 1)) (fun w => ic (X.z w = 9)) fun t w => by row_tac X s t w
  simp only [A9 X, Int.zero_mul, Int.add_zero] at this
  exact this
theorem row22 (h : X.y s = 2) (e : X.d s = 2) : X.aft s * X.B 0 + X.bef s * X.B 3 + X.A 3 * X.B 2 ≤ X.row s := by
  have := prod4 (fun t w => ic (X.Tm s t w)) (fun t => ic (X.y t = X.y s ∧ X.ps s < X.ps t)) (fun t => ic (X.y t = X.y s ∧ X.ps t < X.ps s)) (fun t => ic (X.y t = 3)) (fun t => ic (X.y t = 9)) (fun w => ic (X.z w = 0)) (fun w => ic (X.z w = 3)) (fun w => ic (X.z w = 2)) (fun w => ic (X.z w = 9)) fun t w => by row_tac X s t w
  simp only [A9 X, Int.zero_mul, Int.add_zero] at this
  exact this
theorem row30 (h : X.y s = 3) (e : X.d s = 0) : X.aft s * X.B 0 + X.aft s * X.B 3 ≤ X.row s := by
  have := prod4 (fun t w => ic (X.Tm s t w)) (fun t => ic (X.y t = X.y s ∧ X.ps s < X.ps t)) (fun t => ic (X.y t = X.y s ∧ X.ps s < X.ps t)) (fun t => ic (X.y t = 9)) (fun t => ic (X.y t = 9)) (fun w => ic (X.z w = 0)) (fun w => ic (X.z w = 3)) (fun w => ic (X.z w = 9)) (fun w => ic (X.z w = 9)) fun t w => by row_tac X s t w
  simp only [A9 X, Int.zero_mul, Int.add_zero] at this
  exact this
theorem row31 (h : X.y s = 3) (e : X.d s = 1) : X.aft s * X.B 1 ≤ X.row s := by
  have := prod4 (fun t w => ic (X.Tm s t w)) (fun t => ic (X.y t = X.y s ∧ X.ps s < X.ps t)) (fun t => ic (X.y t = 9)) (fun t => ic (X.y t = 9)) (fun t => ic (X.y t = 9)) (fun w => ic (X.z w = 1)) (fun w => ic (X.z w = 9)) (fun w => ic (X.z w = 9)) (fun w => ic (X.z w = 9)) fun t w => by row_tac X s t w
  simp only [A9 X, Int.zero_mul, Int.add_zero] at this
  exact this
theorem row32 (h : X.y s = 3) (e : X.d s = 2) : X.aft s * X.B 2 ≤ X.row s := by
  have := prod4 (fun t w => ic (X.Tm s t w)) (fun t => ic (X.y t = X.y s ∧ X.ps s < X.ps t)) (fun t => ic (X.y t = 9)) (fun t => ic (X.y t = 9)) (fun t => ic (X.y t = 9)) (fun w => ic (X.z w = 2)) (fun w => ic (X.z w = 9)) (fun w => ic (X.z w = 9)) (fun w => ic (X.z w = 9)) fun t w => by row_tac X s t w
  simp only [A9 X, Int.zero_mul, Int.add_zero] at this
  exact this
end

/-- Different vertices of a group have different numbers of vertices before them. -/
theorem sq_bef (V : Fin M → Prop) (j : Nat) (hV : ∀ s, V s → X.y s = j) : (Su fun s => ic (V s)) * (Su fun s => ic (V s)) ≤ Su fun s => ic (V s) * (2 * X.bef s + 1) := by
  have h : ∀ s t, ic (V s) * ic (V t) ≤ ic (V s) * ic (X.y t = X.y s ∧ X.ps t < X.ps s) + (ic (V t) * ic (X.y s = X.y t ∧ X.ps s < X.ps t) + ic (V s) * ic (s = t)) := by
    intro s t
    simp only [ic_mul]
    refine Int.le_trans ?_ (Int.le_of_eq (Int.add_assoc _ _ _))
    rcases ic_or (V s ∧ V t) with ⟨h1, e1⟩ | ⟨h1, e1⟩
    · have hy := (hV t h1.2).trans (hV s h1.1).symm
      rcases Nat.lt_trichotomy (X.ps t) (X.ps s) with h2 | h2 | h2
      · rw [e1, ic_true (p := V s ∧ X.y t = X.y s ∧ X.ps t < X.ps s) ⟨h1.1, hy, h2⟩]
        have := ic_nonneg (V t ∧ X.y s = X.y t ∧ X.ps s < X.ps t); have := ic_nonneg (V s ∧ s = t); omega
      · rw [e1, ic_true (p := V s ∧ s = t) ⟨h1.1, X.inj s t h2.symm⟩]
        have := ic_nonneg (V t ∧ X.y s = X.y t ∧ X.ps s < X.ps t); have := ic_nonneg (V s ∧ X.y t = X.y s ∧ X.ps t < X.ps s); omega
      · rw [e1, ic_true (p := V t ∧ X.y s = X.y t ∧ X.ps s < X.ps t) ⟨h1.2, hy.symm, h2⟩]
        have := ic_nonneg (V s ∧ X.y t = X.y s ∧ X.ps t < X.ps s); have := ic_nonneg (V s ∧ s = t); omega
    · rw [e1]
      have := ic_nonneg (V s ∧ X.y t = X.y s ∧ X.ps t < X.ps s); have := ic_nonneg (V t ∧ X.y s = X.y t ∧ X.ps s < X.ps t); have := ic_nonneg (V s ∧ s = t); omega
  have h2 := Su_mono fun s => Su_mono (h s)
  rw [Su_mul] at h2
  refine Int.le_trans h2 (Int.le_of_eq ?_)
  simp only [Su_add]
  rw [Su_comm fun s t => ic (V t) * ic (X.y s = X.y t ∧ X.ps s < X.ps t)]
  simp only [Su_smul, Su_one]
  rw [← Su_add, ← Su_add]
  refine Su_ext fun s => ?_
  unfold bef; grind
theorem sq_aft (V : Fin M → Prop) (j : Nat) (hV : ∀ s, V s → X.y s = j) : (Su fun s => ic (V s)) * (Su fun s => ic (V s)) ≤ Su fun s => ic (V s) * (2 * X.aft s + 1) := by
  have h : ∀ s t, ic (V s) * ic (V t) ≤ ic (V s) * ic (X.y t = X.y s ∧ X.ps s < X.ps t) + (ic (V t) * ic (X.y s = X.y t ∧ X.ps t < X.ps s) + ic (V s) * ic (s = t)) := by
    intro s t
    simp only [ic_mul]
    refine Int.le_trans ?_ (Int.le_of_eq (Int.add_assoc _ _ _))
    rcases ic_or (V s ∧ V t) with ⟨h1, e1⟩ | ⟨h1, e1⟩
    · have hy := (hV t h1.2).trans (hV s h1.1).symm
      rcases Nat.lt_trichotomy (X.ps s) (X.ps t) with h2 | h2 | h2
      · rw [e1, ic_true (p := V s ∧ X.y t = X.y s ∧ X.ps s < X.ps t) ⟨h1.1, hy, h2⟩]
        have := ic_nonneg (V t ∧ X.y s = X.y t ∧ X.ps t < X.ps s); have := ic_nonneg (V s ∧ s = t); omega
      · rw [e1, ic_true (p := V s ∧ s = t) ⟨h1.1, X.inj s t h2⟩]
        have := ic_nonneg (V t ∧ X.y s = X.y t ∧ X.ps t < X.ps s); have := ic_nonneg (V s ∧ X.y t = X.y s ∧ X.ps s < X.ps t); omega
      · rw [e1, ic_true (p := V t ∧ X.y s = X.y t ∧ X.ps t < X.ps s) ⟨h1.2, hy.symm, h2⟩]
        have := ic_nonneg (V s ∧ X.y t = X.y s ∧ X.ps s < X.ps t); have := ic_nonneg (V s ∧ s = t); omega
    · rw [e1]
      have := ic_nonneg (V s ∧ X.y t = X.y s ∧ X.ps s < X.ps t); have := ic_nonneg (V t ∧ X.y s = X.y t ∧ X.ps t < X.ps s); have := ic_nonneg (V s ∧ s = t); omega
  have h2 := Su_mono fun s => Su_mono (h s)
  rw [Su_mul] at h2
  refine Int.le_trans h2 (Int.le_of_eq ?_)
  simp only [Su_add]
  rw [Su_comm fun s t => ic (V t) * ic (X.y s = X.y t ∧ X.ps t < X.ps s)]
  simp only [Su_smul, Su_one]
  rw [← Su_add, ← Su_add]
  refine Su_ext fun s => ?_
  unfold aft; grind
theorem bef_aft (s : Fin M) : X.bef s + X.aft s + 1 = X.A (X.y s) := by
  unfold bef aft A
  rw [← Su_one s, ← Su_add, ← Su_add]
  refine Su_ext fun t => ?_
  by_cases h : X.y t = X.y s
  · rcases Nat.lt_trichotomy (X.ps t) (X.ps s) with h2 | h2 | h2
    · rw [ic_true ⟨h, h2⟩, ic_true h, ic_false fun h3 => by omega, ic_false fun h3 => by subst h3; omega]; rfl
    · rw [ic_true (p := s = t) (X.inj s t h2.symm), ic_true h, ic_false fun h3 => by omega, ic_false fun h3 => by omega]; rfl
    · rw [ic_true (p := X.y t = X.y s ∧ X.ps s < X.ps t) ⟨h, h2⟩, ic_true h, ic_false fun h3 => by omega, ic_false fun h3 => by subst h3; omega]; rfl
  · rw [ic_false h, ic_false fun h3 => h h3.1, ic_false fun h3 => h h3.1, ic_false fun h3 => h (by rw [h3])]; rfl
theorem bef_nonneg (s : Fin M) : 0 ≤ X.bef s := Su_nonneg fun _ => ic_nonneg _
theorem aft_nonneg (s : Fin M) : 0 ≤ X.aft s := Su_nonneg fun _ => ic_nonneg _
theorem A_nonneg (j : Nat) : 0 ≤ X.A j := Su_nonneg fun _ => ic_nonneg _
theorem B_nonneg (j : Nat) : 0 ≤ X.B j := Su_nonneg fun _ => ic_nonneg _

/-- the groups have almost the right sizes -/
structure Sizes (e e' G H : Int) : Prop where
  he : 0 ≤ e
  he' : 0 ≤ e'
  b1 : X.B 0 + X.B 3 ≤ X.B 1 + e
  b2 : X.B 0 + X.B 3 ≤ X.B 2 + e
  a1 : X.A 0 + X.A 3 ≤ X.A 1 + e'
  a1' : X.A 1 ≤ X.A 0 + X.A 3 + e'
  a2 : X.A 0 + X.A 3 ≤ X.A 2 + e'
  a2' : X.A 2 ≤ X.A 0 + X.A 3 + e'
  g0 : X.A 0 ≤ G
  g1 : X.A 1 ≤ G
  g2 : X.A 2 ≤ G
  g3 : X.A 3 ≤ G
  hH : X.B 0 + X.B 3 ≤ H
theorem mul_le' {a b c : Int} (h : 0 ≤ c) (h2 : a ≤ b) : 0 ≤ c * (b - a) := Int.mul_nonneg h (by omega)
theorem row_ge {e e' G H : Int} (S : X.Sizes e e' G H) (s : Fin M) :
    X.B 0 * (ic (X.y s = 0) * (2 * X.aft s + 1)) + X.B 0 * (ic (X.y s = 1) * (2 * X.aft s + 1)) + X.B 0 * (ic (X.y s = 2) * (2 * X.aft s + 1)) + (X.B 0 + X.B 3) * (ic (X.y s = 3) * (2 * X.aft s + 1)) + X.B 3 * (ic (X.y s = 0) * (2 * X.bef s + 1)) + X.B 3 * (ic (X.y s = 1) * (2 * X.bef s + 1)) + X.B 3 * (ic (X.y s = 2) * (2 * X.bef s + 1)) + (2 * X.B 0) * (ic (X.y s = 0 ∧ X.d s ≠ 0) * (2 * X.bef s + 1)) + (2 * X.B 0) * (ic (X.y s = 1 ∧ X.d s = 0) * (2 * X.bef s + 1)) + (2 * X.B 3) * (ic (X.y s = 1 ∧ X.d s = 2) * (2 * X.aft s + 1)) + (2 * X.B 3) * (ic (X.y s = 2 ∧ X.d s ≠ 2) * (2 * X.aft s + 1)) + (2 * X.B 0 * X.A 3 - X.B 0 - X.B 3) * ic (X.y s = 0) + (2 * (X.B 0 + X.B 3) * X.A 3 - X.B 0 - X.B 3) * ic (X.y s = 1) + (2 * (X.B 0 + X.B 3) * X.A 3 - X.B 0 - X.B 3) * ic (X.y s = 2) + (0 - X.B 0 - X.B 3) * ic (X.y s = 3) + (4 * X.B 3 * X.A 0) * ic (X.y s = 1 ∧ X.d s = 0) + (4 * X.B 0 * X.A 0 - 4 * X.B 3 * X.A 3) * ic (X.y s = 1 ∧ X.d s = 2) + (0 - 4 * X.B 3 * X.A 3) * ic (X.y s = 2 ∧ X.d s ≠ 2) ≤ 2 * X.row s + 4 * (e * G + e' * H) := by
  have hba := X.bef_aft s
  have hy := X.hy s
  have hd := X.hd s
  rcases (by omega : (X.y s = 0 ∨ X.y s = 1 ∨ X.y s = 2 ∨ X.y s = 3) ∧ (X.d s = 0 ∨ X.d s = 1 ∨ X.d s = 2)) with ⟨hY | hY | hY | hY, hD | hD | hD⟩
  · have hr := X.row00 s hY hD
    have v0 : ic (X.y s = 0) = 1 := ic_true (by omega)
    have v1 : ic (X.y s = 1) = 0 := ic_false (by omega)
    have v2 : ic (X.y s = 2) = 0 := ic_false (by omega)
    have v3 : ic (X.y s = 3) = 0 := ic_false (by omega)
    have v4 : ic (X.y s = 0 ∧ X.d s ≠ 0) = 0 := ic_false (by omega)
    have v5 : ic (X.y s = 1 ∧ X.d s = 0) = 0 := ic_false (by omega)
    have v6 : ic (X.y s = 1 ∧ X.d s = 2) = 0 := ic_false (by omega)
    have v7 : ic (X.y s = 2 ∧ X.d s ≠ 2) = 0 := ic_false (by omega)
    rw [v0, v1, v2, v3, v4, v5, v6, v7]
    rw [hY] at hba
    have hi : X.bef s ≤ G := by have := X.aft_nonneg s; have := S.g0; omega
    have hj : X.aft s ≤ G := by have := X.bef_nonneg s; have := S.g0; omega
    have hG : 0 ≤ G := Int.le_trans (X.A_nonneg 0) S.g0
    have q0 := mul_le' S.he' S.hH
    have q1 := Int.mul_nonneg S.he' (X.B_nonneg 0)
    have q2 := Int.mul_nonneg S.he' (X.B_nonneg 3)
    have q3 := Int.mul_nonneg S.he hG
    clear v0 v1 v2 v3 v4 v5 v6 v7 hY hD
    clear hi hj hG S hy hd
    generalize X.bef s = i at *; generalize X.aft s = j at *; generalize X.row s = R at *
    generalize X.A 0 = u at *; generalize X.A 1 = a1 at *; generalize X.A 2 = a2 at *; generalize X.A 3 = k at *
    generalize X.B 0 = h at *; generalize X.B 1 = b1 at *; generalize X.B 2 = b2 at *; generalize X.B 3 = r at *
    subst hba
    grind
  · have hr := X.row01 s hY hD
    have v0 : ic (X.y s = 0) = 1 := ic_true (by omega)
    have v1 : ic (X.y s = 1) = 0 := ic_false (by omega)
    have v2 : ic (X.y s = 2) = 0 := ic_false (by omega)
    have v3 : ic (X.y s = 3) = 0 := ic_false (by omega)
    have v4 : ic (X.y s = 0 ∧ X.d s ≠ 0) = 1 := ic_true (by omega)
    have v5 : ic (X.y s = 1 ∧ X.d s = 0) = 0 := ic_false (by omega)
    have v6 : ic (X.y s = 1 ∧ X.d s = 2) = 0 := ic_false (by omega)
    have v7 : ic (X.y s = 2 ∧ X.d s ≠ 2) = 0 := ic_false (by omega)
    rw [v0, v1, v2, v3, v4, v5, v6, v7]
    rw [hY] at hba
    have hi : X.bef s ≤ G := by have := X.aft_nonneg s; have := S.g0; omega
    have hj : X.aft s ≤ G := by have := X.bef_nonneg s; have := S.g0; omega
    have hG : 0 ≤ G := Int.le_trans (X.A_nonneg 0) S.g0
    have q0 := mul_le' (X.bef_nonneg s) S.b1
    have q1 := mul_le' (X.B_nonneg 0) S.a1
    have q2 := mul_le' S.he hi
    have q3 := mul_le' S.he' S.hH
    have q4 := Int.mul_nonneg S.he' (X.B_nonneg 0)
    have q5 := Int.mul_nonneg S.he' (X.B_nonneg 3)
    have q6 := Int.mul_nonneg S.he hG
    clear v0 v1 v2 v3 v4 v5 v6 v7 hY hD
    clear hi hj hG S hy hd
    generalize X.bef s = i at *; generalize X.aft s = j at *; generalize X.row s = R at *
    generalize X.A 0 = u at *; generalize X.A 1 = a1 at *; generalize X.A 2 = a2 at *; generalize X.A 3 = k at *
    generalize X.B 0 = h at *; generalize X.B 1 = b1 at *; generalize X.B 2 = b2 at *; generalize X.B 3 = r at *
    subst hba
    grind
  · have hr := X.row02 s hY hD
    have v0 : ic (X.y s = 0) = 1 := ic_true (by omega)
    have v1 : ic (X.y s = 1) = 0 := ic_false (by omega)
    have v2 : ic (X.y s = 2) = 0 := ic_false (by omega)
    have v3 : ic (X.y s = 3) = 0 := ic_false (by omega)
    have v4 : ic (X.y s = 0 ∧ X.d s ≠ 0) = 1 := ic_true (by omega)
    have v5 : ic (X.y s = 1 ∧ X.d s = 0) = 0 := ic_false (by omega)
    have v6 : ic (X.y s = 1 ∧ X.d s = 2) = 0 := ic_false (by omega)
    have v7 : ic (X.y s = 2 ∧ X.d s ≠ 2) = 0 := ic_false (by omega)
    rw [v0, v1, v2, v3, v4, v5, v6, v7]
    rw [hY] at hba
    have hi : X.bef s ≤ G := by have := X.aft_nonneg s; have := S.g0; omega
    have hj : X.aft s ≤ G := by have := X.bef_nonneg s; have := S.g0; omega
    have hG : 0 ≤ G := Int.le_trans (X.A_nonneg 0) S.g0
    have q0 := mul_le' (X.bef_nonneg s) S.b2
    have q1 := mul_le' (X.B_nonneg 0) S.a2
    have q2 := mul_le' S.he hi
    have q3 := mul_le' S.he' S.hH
    have q4 := Int.mul_nonneg S.he' (X.B_nonneg 0)
    have q5 := Int.mul_nonneg S.he' (X.B_nonneg 3)
    have q6 := Int.mul_nonneg S.he hG
    clear v0 v1 v2 v3 v4 v5 v6 v7 hY hD
    clear hi hj hG S hy hd
    generalize X.bef s = i at *; generalize X.aft s = j at *; generalize X.row s = R at *
    generalize X.A 0 = u at *; generalize X.A 1 = a1 at *; generalize X.A 2 = a2 at *; generalize X.A 3 = k at *
    generalize X.B 0 = h at *; generalize X.B 1 = b1 at *; generalize X.B 2 = b2 at *; generalize X.B 3 = r at *
    subst hba
    grind
  · have hr := X.row10 s hY hD
    have v0 : ic (X.y s = 0) = 0 := ic_false (by omega)
    have v1 : ic (X.y s = 1) = 1 := ic_true (by omega)
    have v2 : ic (X.y s = 2) = 0 := ic_false (by omega)
    have v3 : ic (X.y s = 3) = 0 := ic_false (by omega)
    have v4 : ic (X.y s = 0 ∧ X.d s ≠ 0) = 0 := ic_false (by omega)
    have v5 : ic (X.y s = 1 ∧ X.d s = 0) = 1 := ic_true (by omega)
    have v6 : ic (X.y s = 1 ∧ X.d s = 2) = 0 := ic_false (by omega)
    have v7 : ic (X.y s = 2 ∧ X.d s ≠ 2) = 0 := ic_false (by omega)
    rw [v0, v1, v2, v3, v4, v5, v6, v7]
    rw [hY] at hba
    have hi : X.bef s ≤ G := by have := X.aft_nonneg s; have := S.g1; omega
    have hj : X.aft s ≤ G := by have := X.bef_nonneg s; have := S.g1; omega
    have hG : 0 ≤ G := Int.le_trans (X.A_nonneg 0) S.g0
    have q0 := mul_le' (X.bef_nonneg s) S.b2
    have q1 := mul_le' (X.A_nonneg 2) S.b1
    have q2 := mul_le' (Int.add_nonneg (X.B_nonneg 0) (X.B_nonneg 3)) S.a2
    have q3 := mul_le' (X.B_nonneg 0) S.a1'
    have q4 := mul_le' S.he hi
    have q5 := mul_le' S.he S.g2
    have q6 := mul_le' S.he' S.hH
    have q7 := Int.mul_nonneg S.he' (X.B_nonneg 0)
    have q8 := Int.mul_nonneg S.he' (X.B_nonneg 3)
    have q9 := Int.mul_nonneg S.he hG
    clear v0 v1 v2 v3 v4 v5 v6 v7 hY hD
    clear hi hj hG S hy hd
    generalize X.bef s = i at *; generalize X.aft s = j at *; generalize X.row s = R at *
    generalize X.A 0 = u at *; generalize X.A 1 = a1 at *; generalize X.A 2 = a2 at *; generalize X.A 3 = k at *
    generalize X.B 0 = h at *; generalize X.B 1 = b1 at *; generalize X.B 2 = b2 at *; generalize X.B 3 = r at *
    subst hba
    grind
  · have hr := X.row11 s hY hD
    have v0 : ic (X.y s = 0) = 0 := ic_false (by omega)
    have v1 : ic (X.y s = 1) = 1 := ic_true (by omega)
    have v2 : ic (X.y s = 2) = 0 := ic_false (by omega)
    have v3 : ic (X.y s = 3) = 0 := ic_false (by omega)
    have v4 : ic (X.y s = 0 ∧ X.d s ≠ 0) = 0 := ic_false (by omega)
    have v5 : ic (X.y s = 1 ∧ X.d s = 0) = 0 := ic_false (by omega)
    have v6 : ic (X.y s = 1 ∧ X.d s = 2) = 0 := ic_false (by omega)
    have v7 : ic (X.y s = 2 ∧ X.d s ≠ 2) = 0 := ic_false (by omega)
    rw [v0, v1, v2, v3, v4, v5, v6, v7]
    rw [hY] at hba
    have hi : X.bef s ≤ G := by have := X.aft_nonneg s; have := S.g1; omega
    have hj : X.aft s ≤ G := by have := X.bef_nonneg s; have := S.g1; omega
    have hG : 0 ≤ G := Int.le_trans (X.A_nonneg 0) S.g0
    have q0 := mul_le' (X.A_nonneg 3) S.b1
    have q1 := mul_le' S.he S.g3
    have q2 := mul_le' S.he' S.hH
    have q3 := Int.mul_nonneg S.he' (X.B_nonneg 0)
    have q4 := Int.mul_nonneg S.he' (X.B_nonneg 3)
    have q5 := Int.mul_nonneg S.he hG
    clear v0 v1 v2 v3 v4 v5 v6 v7 hY hD
    clear hi hj hG S hy hd
    generalize X.bef s = i at *; generalize X.aft s = j at *; generalize X.row s = R at *
    generalize X.A 0 = u at *; generalize X.A 1 = a1 at *; generalize X.A 2 = a2 at *; generalize X.A 3 = k at *
    generalize X.B 0 = h at *; generalize X.B 1 = b1 at *; generalize X.B 2 = b2 at *; generalize X.B 3 = r at *
    subst hba
    grind
  · have hr := X.row12 s hY hD
    have v0 : ic (X.y s = 0) = 0 := ic_false (by omega)
    have v1 : ic (X.y s = 1) = 1 := ic_true (by omega)
    have v2 : ic (X.y s = 2) = 0 := ic_false (by omega)
    have v3 : ic (X.y s = 3) = 0 := ic_false (by omega)
    have v4 : ic (X.y s = 0 ∧ X.d s ≠ 0) = 0 := ic_false (by omega)
    have v5 : ic (X.y s = 1 ∧ X.d s = 0) = 0 := ic_false (by omega)
    have v6 : ic (X.y s = 1 ∧ X.d s = 2) = 1 := ic_true (by omega)
    have v7 : ic (X.y s = 2 ∧ X.d s ≠ 2) = 0 := ic_false (by omega)
    rw [v0, v1, v2, v3, v4, v5, v6, v7]
    rw [hY] at hba
    have hi : X.bef s ≤ G := by have := X.aft_nonneg s; have := S.g1; omega
    have hj : X.aft s ≤ G := by have := X.bef_nonneg s; have := S.g1; omega
    have hG : 0 ≤ G := Int.le_trans (X.A_nonneg 0) S.g0
    have q0 := mul_le' (X.A_nonneg 0) S.b2
    have q1 := mul_le' (X.aft_nonneg s) S.b1
    have q2 := mul_le' (X.B_nonneg 0) S.a2
    have q3 := mul_le' (X.B_nonneg 3) S.a1'
    have q4 := mul_le' S.he hj
    have q5 := mul_le' S.he S.g0
    have q6 := mul_le' S.he' S.hH
    have q7 := Int.mul_nonneg S.he' (X.B_nonneg 0)
    have q8 := Int.mul_nonneg S.he' (X.B_nonneg 3)
    have q9 := Int.mul_nonneg S.he hG
    clear v0 v1 v2 v3 v4 v5 v6 v7 hY hD
    clear hi hj hG S hy hd
    generalize X.bef s = i at *; generalize X.aft s = j at *; generalize X.row s = R at *
    generalize X.A 0 = u at *; generalize X.A 1 = a1 at *; generalize X.A 2 = a2 at *; generalize X.A 3 = k at *
    generalize X.B 0 = h at *; generalize X.B 1 = b1 at *; generalize X.B 2 = b2 at *; generalize X.B 3 = r at *
    subst hba
    grind
  · have hr := X.row20 s hY hD
    have v0 : ic (X.y s = 0) = 0 := ic_false (by omega)
    have v1 : ic (X.y s = 1) = 0 := ic_false (by omega)
    have v2 : ic (X.y s = 2) = 1 := ic_true (by omega)
    have v3 : ic (X.y s = 3) = 0 := ic_false (by omega)
    have v4 : ic (X.y s = 0 ∧ X.d s ≠ 0) = 0 := ic_false (by omega)
    have v5 : ic (X.y s = 1 ∧ X.d s = 0) = 0 := ic_false (by omega)
    have v6 : ic (X.y s = 1 ∧ X.d s = 2) = 0 := ic_false (by omega)
    have v7 : ic (X.y s = 2 ∧ X.d s ≠ 2) = 1 := ic_true (by omega)
    rw [v0, v1, v2, v3, v4, v5, v6, v7]
    rw [hY] at hba
    have hi : X.bef s ≤ G := by have := X.aft_nonneg s; have := S.g2; omega
    have hj : X.aft s ≤ G := by have := X.bef_nonneg s; have := S.g2; omega
    have hG : 0 ≤ G := Int.le_trans (X.A_nonneg 0) S.g0
    have q0 := mul_le' (X.aft_nonneg s) S.b1
    have q1 := mul_le' (X.B_nonneg 3) S.a2'
    have q2 := mul_le' S.he hj
    have q3 := mul_le' S.he' S.hH
    have q4 := Int.mul_nonneg S.he' (X.B_nonneg 0)
    have q5 := Int.mul_nonneg S.he' (X.B_nonneg 3)
    have q6 := Int.mul_nonneg S.he hG
    clear v0 v1 v2 v3 v4 v5 v6 v7 hY hD
    clear hi hj hG S hy hd
    generalize X.bef s = i at *; generalize X.aft s = j at *; generalize X.row s = R at *
    generalize X.A 0 = u at *; generalize X.A 1 = a1 at *; generalize X.A 2 = a2 at *; generalize X.A 3 = k at *
    generalize X.B 0 = h at *; generalize X.B 1 = b1 at *; generalize X.B 2 = b2 at *; generalize X.B 3 = r at *
    subst hba
    grind
  · have hr := X.row21 s hY hD
    have v0 : ic (X.y s = 0) = 0 := ic_false (by omega)
    have v1 : ic (X.y s = 1) = 0 := ic_false (by omega)
    have v2 : ic (X.y s = 2) = 1 := ic_true (by omega)
    have v3 : ic (X.y s = 3) = 0 := ic_false (by omega)
    have v4 : ic (X.y s = 0 ∧ X.d s ≠ 0) = 0 := ic_false (by omega)
    have v5 : ic (X.y s = 1 ∧ X.d s = 0) = 0 := ic_false (by omega)
    have v6 : ic (X.y s = 1 ∧ X.d s = 2) = 0 := ic_false (by omega)
    have v7 : ic (X.y s = 2 ∧ X.d s ≠ 2) = 1 := ic_true (by omega)
    rw [v0, v1, v2, v3, v4, v5, v6, v7]
    rw [hY] at hba
    have hi : X.bef s ≤ G := by have := X.aft_nonneg s; have := S.g2; omega
    have hj : X.aft s ≤ G := by have := X.bef_nonneg s; have := S.g2; omega
    have hG : 0 ≤ G := Int.le_trans (X.A_nonneg 0) S.g0
    have q0 := mul_le' (X.B_nonneg 3) S.a1
    have q1 := mul_le' (X.aft_nonneg s) S.b2
    have q2 := mul_le' (X.A_nonneg 3) S.b1
    have q3 := mul_le' (X.B_nonneg 3) S.a2'
    have q4 := mul_le' S.he hj
    have q5 := mul_le' S.he S.g3
    have q6 := Int.mul_nonneg (X.B_nonneg 3) (X.A_nonneg 3)
    have q7 := mul_le' S.he' S.hH
    have q8 := Int.mul_nonneg S.he' (X.B_nonneg 0)
    have q9 := Int.mul_nonneg S.he' (X.B_nonneg 3)
    have q10 := Int.mul_nonneg S.he hG
    clear v0 v1 v2 v3 v4 v5 v6 v7 hY hD
    clear hi hj hG S hy hd
    generalize X.bef s = i at *; generalize X.aft s = j at *; generalize X.row s = R at *
    generalize X.A 0 = u at *; generalize X.A 1 = a1 at *; generalize X.A 2 = a2 at *; generalize X.A 3 = k at *
    generalize X.B 0 = h at *; generalize X.B 1 = b1 at *; generalize X.B 2 = b2 at *; generalize X.B 3 = r at *
    subst hba
    grind
  · have hr := X.row22 s hY hD
    have v0 : ic (X.y s = 0) = 0 := ic_false (by omega)
    have v1 : ic (X.y s = 1) = 0 := ic_false (by omega)
    have v2 : ic (X.y s = 2) = 1 := ic_true (by omega)
    have v3 : ic (X.y s = 3) = 0 := ic_false (by omega)
    have v4 : ic (X.y s = 0 ∧ X.d s ≠ 0) = 0 := ic_false (by omega)
    have v5 : ic (X.y s = 1 ∧ X.d s = 0) = 0 := ic_false (by omega)
    have v6 : ic (X.y s = 1 ∧ X.d s = 2) = 0 := ic_false (by omega)
    have v7 : ic (X.y s = 2 ∧ X.d s ≠ 2) = 0 := ic_false (by omega)
    rw [v0, v1, v2, v3, v4, v5, v6, v7]
    rw [hY] at hba
    have hi : X.bef s ≤ G := by have := X.aft_nonneg s; have := S.g2; omega
    have hj : X.aft s ≤ G := by have := X.bef_nonneg s; have := S.g2; omega
    have hG : 0 ≤ G := Int.le_trans (X.A_nonneg 0) S.g0
    have q0 := mul_le' (X.A_nonneg 3) S.b2
    have q1 := mul_le' S.he S.g3
    have q2 := mul_le' S.he' S.hH
    have q3 := Int.mul_nonneg S.he' (X.B_nonneg 0)
    have q4 := Int.mul_nonneg S.he' (X.B_nonneg 3)
    have q5 := Int.mul_nonneg S.he hG
    clear v0 v1 v2 v3 v4 v5 v6 v7 hY hD
    clear hi hj hG S hy hd
    generalize X.bef s = i at *; generalize X.aft s = j at *; generalize X.row s = R at *
    generalize X.A 0 = u at *; generalize X.A 1 = a1 at *; generalize X.A 2 = a2 at *; generalize X.A 3 = k at *
    generalize X.B 0 = h at *; generalize X.B 1 = b1 at *; generalize X.B 2 = b2 at *; generalize X.B 3 = r at *
    subst hba
    grind
  · have hr := X.row30 s hY hD
    have v0 : ic (X.y s = 0) = 0 := ic_false (by omega)
    have v1 : ic (X.y s = 1) = 0 := ic_false (by omega)
    have v2 : ic (X.y s = 2) = 0 := ic_false (by omega)
    have v3 : ic (X.y s = 3) = 1 := ic_true (by omega)
    have v4 : ic (X.y s = 0 ∧ X.d s ≠ 0) = 0 := ic_false (by omega)
    have v5 : ic (X.y s = 1 ∧ X.d s = 0) = 0 := ic_false (by omega)
    have v6 : ic (X.y s = 1 ∧ X.d s = 2) = 0 := ic_false (by omega)
    have v7 : ic (X.y s = 2 ∧ X.d s ≠ 2) = 0 := ic_false (by omega)
    rw [v0, v1, v2, v3, v4, v5, v6, v7]
    rw [hY] at hba
    have hi : X.bef s ≤ G := by have := X.aft_nonneg s; have := S.g3; omega
    have hj : X.aft s ≤ G := by have := X.bef_nonneg s; have := S.g3; omega
    have hG : 0 ≤ G := Int.le_trans (X.A_nonneg 0) S.g0
    have q0 := mul_le' S.he' S.hH
    have q1 := Int.mul_nonneg S.he' (X.B_nonneg 0)
    have q2 := Int.mul_nonneg S.he' (X.B_nonneg 3)
    have q3 := Int.mul_nonneg S.he hG
    clear v0 v1 v2 v3 v4 v5 v6 v7 hY hD
    clear hi hj hG S hy hd
    generalize X.bef s = i at *; generalize X.aft s = j at *; generalize X.row s = R at *
    generalize X.A 0 = u at *; generalize X.A 1 = a1 at *; generalize X.A 2 = a2 at *; generalize X.A 3 = k at *
    generalize X.B 0 = h at *; generalize X.B 1 = b1 at *; generalize X.B 2 = b2 at *; generalize X.B 3 = r at *
    subst hba
    grind
  · have hr := X.row31 s hY hD
    have v0 : ic (X.y s = 0) = 0 := ic_false (by omega)
    have v1 : ic (X.y s = 1) = 0 := ic_false (by omega)
    have v2 : ic (X.y s = 2) = 0 := ic_false (by omega)
    have v3 : ic (X.y s = 3) = 1 := ic_true (by omega)
    have v4 : ic (X.y s = 0 ∧ X.d s ≠ 0) = 0 := ic_false (by omega)
    have v5 : ic (X.y s = 1 ∧ X.d s = 0) = 0 := ic_false (by omega)
    have v6 : ic (X.y s = 1 ∧ X.d s = 2) = 0 := ic_false (by omega)
    have v7 : ic (X.y s = 2 ∧ X.d s ≠ 2) = 0 := ic_false (by omega)
    rw [v0, v1, v2, v3, v4, v5, v6, v7]
    rw [hY] at hba
    have hi : X.bef s ≤ G := by have := X.aft_nonneg s; have := S.g3; omega
    have hj : X.aft s ≤ G := by have := X.bef_nonneg s; have := S.g3; omega
    have hG : 0 ≤ G := Int.le_trans (X.A_nonneg 0) S.g0
    have q0 := mul_le' (X.aft_nonneg s) S.b1
    have q1 := mul_le' S.he hj
    have q2 := mul_le' S.he' S.hH
    have q3 := Int.mul_nonneg S.he' (X.B_nonneg 0)
    have q4 := Int.mul_nonneg S.he' (X.B_nonneg 3)
    have q5 := Int.mul_nonneg S.he hG
    clear v0 v1 v2 v3 v4 v5 v6 v7 hY hD
    clear hi hj hG S hy hd
    generalize X.bef s = i at *; generalize X.aft s = j at *; generalize X.row s = R at *
    generalize X.A 0 = u at *; generalize X.A 1 = a1 at *; generalize X.A 2 = a2 at *; generalize X.A 3 = k at *
    generalize X.B 0 = h at *; generalize X.B 1 = b1 at *; generalize X.B 2 = b2 at *; generalize X.B 3 = r at *
    subst hba
    grind
  · have hr := X.row32 s hY hD
    have v0 : ic (X.y s = 0) = 0 := ic_false (by omega)
    have v1 : ic (X.y s = 1) = 0 := ic_false (by omega)
    have v2 : ic (X.y s = 2) = 0 := ic_false (by omega)
    have v3 : ic (X.y s = 3) = 1 := ic_true (by omega)
    have v4 : ic (X.y s = 0 ∧ X.d s ≠ 0) = 0 := ic_false (by omega)
    have v5 : ic (X.y s = 1 ∧ X.d s = 0) = 0 := ic_false (by omega)
    have v6 : ic (X.y s = 1 ∧ X.d s = 2) = 0 := ic_false (by omega)
    have v7 : ic (X.y s = 2 ∧ X.d s ≠ 2) = 0 := ic_false (by omega)
    rw [v0, v1, v2, v3, v4, v5, v6, v7]
    rw [hY] at hba
    have hi : X.bef s ≤ G := by have := X.aft_nonneg s; have := S.g3; omega
    have hj : X.aft s ≤ G := by have := X.bef_nonneg s; have := S.g3; omega
    have hG : 0 ≤ G := Int.le_trans (X.A_nonneg 0) S.g0
    have q0 := mul_le' (X.aft_nonneg s) S.b2
    have q1 := mul_le' S.he hj
    have q2 := mul_le' S.he' S.hH
    have q3 := Int.mul_nonneg S.he' (X.B_nonneg 0)
    have q4 := Int.mul_nonneg S.he' (X.B_nonneg 3)
    have q5 := Int.mul_nonneg S.he hG
    clear v0 v1 v2 v3 v4 v5 v6 v7 hY hD
    clear hi hj hG S hy hd
    generalize X.bef s = i at *; generalize X.aft s = j at *; generalize X.row s = R at *
    generalize X.A 0 = u at *; generalize X.A 1 = a1 at *; generalize X.A 2 = a2 at *; generalize X.A 3 = k at *
    generalize X.B 0 = h at *; generalize X.B 1 = b1 at *; generalize X.B 2 = b2 at *; generalize X.B 3 = r at *
    subst hba
    grind

/-- numbers of edges at `q` with a wrong page: to `S₀`, to `S₁` (two pages), to `S₂` -/
noncomputable def x0 : Int := Su fun s => ic (X.y s = 0 ∧ X.d s ≠ 0)
noncomputable def y0 : Int := Su fun s => ic (X.y s = 1 ∧ X.d s = 0)
noncomputable def y2 : Int := Su fun s => ic (X.y s = 1 ∧ X.d s = 2)
noncomputable def z2 : Int := Su fun s => ic (X.y s = 2 ∧ X.d s ≠ 2)
theorem x0_nonneg : 0 ≤ X.x0 := Su_nonneg fun _ => ic_nonneg _
theorem y0_nonneg : 0 ≤ X.y0 := Su_nonneg fun _ => ic_nonneg _
theorem y2_nonneg : 0 ≤ X.y2 := Su_nonneg fun _ => ic_nonneg _
theorem z2_nonneg : 0 ≤ X.z2 := Su_nonneg fun _ => ic_nonneg _
theorem master {e e' G H : Int} (S : X.Sizes e e' G H) :
    X.B 0 * (X.A 0 * X.A 0) + X.B 0 * (X.A 1 * X.A 1) + X.B 0 * (X.A 2 * X.A 2) + (X.B 0 + X.B 3) * (X.A 3 * X.A 3) + X.B 3 * (X.A 0 * X.A 0) + X.B 3 * (X.A 1 * X.A 1) + X.B 3 * (X.A 2 * X.A 2)
      + 2 * X.B 0 * (X.x0 * X.x0) + 2 * X.B 0 * (X.y0 * X.y0) + 2 * X.B 3 * (X.y2 * X.y2) + 2 * X.B 3 * (X.z2 * X.z2)
      + (2 * X.B 0 * X.A 3 - X.B 0 - X.B 3) * X.A 0 + (2 * (X.B 0 + X.B 3) * X.A 3 - X.B 0 - X.B 3) * X.A 1 + (2 * (X.B 0 + X.B 3) * X.A 3 - X.B 0 - X.B 3) * X.A 2 + (0 - X.B 0 - X.B 3) * X.A 3
      + (4 * X.B 3 * X.A 0) * X.y0 + (4 * X.B 0 * X.A 0 - 4 * X.B 3 * X.A 3) * X.y2 + (0 - 4 * X.B 3 * X.A 3) * X.z2 ≤
    2 * (X.cost + (X.n1 * M + X.n2 * M)) + 4 * (e * G + e' * H) * M := by
  have h1 := Su_mono fun s => X.row_ge S s
  simp only [Su_add, Su_smul, Su_const] at h1
  have h2 : Su (fun s => X.row s) ≤ X.cost + (X.n1 * M + X.n2 * M) := X.cost_ge
  have hB := X.B_nonneg 0
  have hB' := X.B_nonneg 3
  have a0 := mul_le' hB (X.sq_aft (fun s => X.y s = 0) 0 fun _ h => h)
  have a1 := mul_le' hB (X.sq_aft (fun s => X.y s = 1) 1 fun _ h => h)
  have a2 := mul_le' hB (X.sq_aft (fun s => X.y s = 2) 2 fun _ h => h)
  have a3 := mul_le' (Int.add_nonneg hB hB') (X.sq_aft (fun s => X.y s = 3) 3 fun _ h => h)
  have b0 := mul_le' hB' (X.sq_bef (fun s => X.y s = 0) 0 fun _ h => h)
  have b1 := mul_le' hB' (X.sq_bef (fun s => X.y s = 1) 1 fun _ h => h)
  have b2 := mul_le' hB' (X.sq_bef (fun s => X.y s = 2) 2 fun _ h => h)
  have c0 := mul_le' hB (X.sq_bef (fun s => X.y s = 0 ∧ X.d s ≠ 0) 0 fun _ h => h.1)
  have c1 := mul_le' hB (X.sq_bef (fun s => X.y s = 1 ∧ X.d s = 0) 1 fun _ h => h.1)
  have c2 := mul_le' hB' (X.sq_aft (fun s => X.y s = 1 ∧ X.d s = 2) 1 fun _ h => h.1)
  have c3 := mul_le' hB' (X.sq_aft (fun s => X.y s = 2 ∧ X.d s ≠ 2) 2 fun _ h => h.1)
  have eA : ∀ j, (Su fun s => ic (X.y s = j)) = X.A j := fun _ => rfl
  simp only [eA] at h1 a0 a1 a2 a3 b0 b1 b2
  have e0 : (Su fun s => ic (X.y s = 0 ∧ X.d s ≠ 0)) = X.x0 := rfl
  have e1 : (Su fun s => ic (X.y s = 1 ∧ X.d s = 0)) = X.y0 := rfl
  have e2 : (Su fun s => ic (X.y s = 1 ∧ X.d s = 2)) = X.y2 := rfl
  have e3 : (Su fun s => ic (X.y s = 2 ∧ X.d s ≠ 2)) = X.z2 := rfl
  rw [e1, e2, e3] at h1
  rw [e0] at c0; rw [e1] at c1; rw [e2] at c2; rw [e3] at c3
  grind
end Data
end BookCrossing.Stable.Star
