import BookCrossing.K6.Exact.Energy
/-! From drawings to lists of types, with the order of the vertices inside the gaps. -/
namespace BookCrossing.K6.Exact
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
open BookCrossing.Num (K cnt)

/-- Every drawing gives types with `co ≤ cr`. Inside a gap the vertices are ordered by `κ`; for two vertices in the same gap `cr` is the number for this order. (The gap after the last vertex of the first part comes before the gap in front of the first one.) -/
theorem exists_types_order {m : Nat} (hm : 0 < m) (n : Nat) (D : BookDrawing m n 3) :
    ∃ (ty : Fin n → Ty m) (κ : Fin n → Nat), (∀ p q, κ p = κ q → p = q) ∧ (∀ p q, p ≠ q → Ty.co (ty p) (ty q) ≤ cr D p q) ∧
      ∀ p q, (ty p).g = (ty q).g → κ p < κ q → cr D p q = cnt m (ty p).g (ty p).g (ty p).fn (ty q).fn := by
  obtain ⟨σ, hσ, hs⟩ := exists_sorting D.a D.a_inj
  have hgap := fun p => exists_gap m (fun r => D.a (σ r)) hσ (D.b p)
  let g : Fin n → Nat := fun p => Classical.choose (hgap p)
  have hg : ∀ p, g p ≤ m := fun p => (Classical.choose_spec (hgap p)).1
  have hr : ∀ p, ∀ r : Fin m, D.a (σ r) < D.b p ↔ r.val < g p := fun p => (Classical.choose_spec (hgap p)).2
  let γ : Fin n → Fin m := fun p => if h : g p < m then ⟨g p, h⟩ else ⟨0, hm⟩
  let ty : Fin n → Ty m := fun p => tyOf D σ (γ p) p
  have g1 : ∀ p, g p < m → (ty p).g.val = g p := fun p h => by show (γ p).val = _; simp only [γ, dite_eq_left h]
  have g2 : ∀ p, ¬ g p < m → (ty p).g.val = 0 := fun p h => by show (γ p).val = _; simp only [γ, dite_eq_right h]
  have mono : ∀ p q, D.b p < D.b q → g p ≤ g q := by
    intro p q hpq
    rcases Nat.lt_or_ge (g q) (g p) with h | h
    · have h6 : g q < m := by have := hg p; omega
      have h1 := (hr p ⟨g q, h6⟩).mpr h
      have h2 := (hr q ⟨g q, h6⟩).mp (Nat.lt_trans h1 hpq)
      exact absurd h2 (Nat.lt_irrefl _)
    · exact h
  -- a number larger than all positions
  let M : Nat := sumFin n (fun p => D.b p) + 1
  have hM : ∀ p, D.b p < M := by
    intro p
    have : ∀ (n : Nat) (F : Fin n → Nat) (p : Fin n), F p ≤ sumFin n F := by
      intro n
      induction n with
      | zero => intro _ p; exact absurd p.isLt (Nat.not_lt_zero _)
      | succ n ih =>
        intro F p
        rw [sumFin_last]
        by_cases e : p.val < n
        · have := ih (fun i => F i.castSucc) ⟨p.val, e⟩
          exact Nat.le_trans this (Nat.le_add_right _ _)
        · have : p = Fin.last n := Fin.ext (by have := p.isLt; show p.val = n; omega)
          rw [this]; exact Nat.le_add_left _ _
    exact Nat.lt_succ_of_le (this n (fun p => D.b p) p)
  let κ : Fin n → Nat := fun p => if g p < m then M + D.b p else D.b p
  have k1 : ∀ p, g p < m → κ p = M + D.b p := fun p h => ite_eq_left h
  have k2 : ∀ p, ¬ g p < m → κ p = D.b p := fun p h => ite_eq_right h
  have e : ∀ p q, D.b p < D.b q → cr D p q = cnt m (g p) (g q) (ty p).fn (ty q).fn := fun p q hpq => cr_eq_cnt D σ hσ hs hpq (hr p) (hr q) _ _
  have ord : ∀ p q, D.b p < D.b q → Ty.co (ty p) (ty q) ≤ cr D p q := by
    intro p q hpq
    rw [e p q hpq]
    have hle := mono p q hpq
    unfold Ty.co
    by_cases h2 : g q < m
    · have h1 : g p < m := by omega
      rw [g1 p h1, g1 q h2]
      rcases Nat.lt_or_eq_of_le hle with h3 | h3
      · rw [ite_eq_left h3]; exact Nat.le_refl _
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ← h3]; exact Nat.min_le_left _ _
    · have h2' : g q = m := by have := hg q; omega
      by_cases h1 : g p < m
      · rw [g1 p h1, g2 q h2, h2', cnt_wrap1]
        rcases Nat.eq_zero_or_pos (g p) with h3 | h3
        · rw [h3, ite_eq_right (Nat.lt_irrefl 0), ite_eq_right (Nat.lt_irrefl 0)]; exact Nat.min_le_right _ _
        · rw [ite_eq_right (Nat.not_lt_zero _), ite_eq_left h3]; exact Nat.le_refl _
      · have h1' : g p = m := by have := hg p; omega
        rw [g2 p h1, g2 q h2, h1', h2', cnt_wrap2, ite_eq_right (Nat.lt_irrefl 0), ite_eq_right (Nat.lt_irrefl 0)]; exact Nat.min_le_left _ _
  refine ⟨ty, κ, fun p q h => ?_, fun p q hpq => ?_, fun p q hgg hκ => ?_⟩
  · have h1 := hM p; have h2 := hM q
    apply D.b_inj
    by_cases c1 : g p < m <;> by_cases c2 : g q < m
    · rw [k1 p c1, k1 q c2] at h; omega
    · rw [k1 p c1, k2 q c2] at h; omega
    · rw [k2 p c1, k1 q c2] at h; omega
    · rw [k2 p c1, k2 q c2] at h; exact h
  · rcases Nat.lt_trichotomy (D.b p) (D.b q) with h | h | h
    · exact ord p q h
    · exact absurd (D.b_inj _ _ h) hpq
    · rw [cr_symm D hpq, Ty.co_symm]; exact ord q p h
  · have h1 := hM p; have h2 := hM q
    have hgg : (ty p).g.val = (ty q).g.val := congrArg Fin.val hgg
    have hne : p ≠ q := fun h => by rw [h] at hκ; exact absurd hκ (Nat.lt_irrefl _)
    by_cases c1 : g p < m <;> by_cases c2 : g q < m
    · rw [k1 p c1, k1 q c2] at hκ
      rw [g1 p c1, g1 q c2] at hgg
      rw [e p q (by omega), g1 p c1, hgg]
    · rw [k1 p c1, k2 q c2] at hκ; omega
    · -- `p` lies after the last vertex of the first part, `q` in front of the first one
      rw [g2 p c1, g1 q c2] at hgg
      have h3 : g p = m := by have := hg p; omega
      have h4 : D.b q < D.b p := by
        rcases Nat.lt_trichotomy (D.b p) (D.b q) with h | h | h
        · have := mono p q h; omega
        · exact absurd (D.b_inj _ _ h) hne
        · exact h
      rw [cr_symm D hne, e q p h4, g2 p c1, h3, cnt_wrap1, ← hgg]
    · rw [k2 p c1, k2 q c2] at hκ
      have h3 : g p = m := by have := hg p; omega
      have h4 : g q = m := by have := hg q; omega
      rw [e p q hκ, g2 p c1, h3, h4, cnt_wrap2]

/-! ### Types as numbers -/
theorem geo6 : Geo 6 := by decide +kernel
/-- the number of a type -/
def idx (x : Ty 6) : Nat := 729 * x.g.val + code 6 (rel x)
theorem idx_lt (x : Ty 6) : idx x < 4374 := by
  have h1 := x.g.isLt; have h2 := code_lt6 (rel_lt x)
  unfold idx; omega
theorem gap_idx (x : Ty 6) : gap (idx x) = x.g.val := gap_mk x.g.isLt (code_lt6 (rel_lt x))
theorem cd_idx (x : Ty 6) : cd (idx x) = code 6 (rel x) := cd_mk (code_lt6 (rel_lt x))
theorem crel_idx (d : Nat) (x y : Ty 6) : crel 6 d (uncode (cd (idx x))) (uncode (cd (idx y))) = crel 6 d (rel x) (rel y) := by
  rw [cd_idx, cd_idx]
  exact crel_congr d (fun i hi => uncode_eq _ (rel_lt x) i hi) (fun i hi => uncode_eq _ (rel_lt y) i hi)
theorem D_idx (x y : Ty 6) : D (idx x) (idx y) = Ty.co x y := by
  have h1 := x.g.isLt; have h2 := y.g.isLt
  have e : (gap (idx y) + 6 - gap (idx x)) % 6 = dist x y := by
    rw [gap_idx, gap_idx]; unfold dist; split <;> omega
  unfold D cst ordc
  rw [e, crel_idx, crel_idx, crel_idx]
  by_cases h : dist x y = 0
  · rw [ite_eq_left h, co_rel0 geo6 x y h]
  · rw [ite_eq_right h, co_rel geo6 x y h]
/-- number of crossings of two vertices in the same gap, in this order -/
theorem ordc_idx (x y : Ty 6) (h : x.g = y.g) : cnt 6 x.g x.g x.fn y.fn = ordc (cd (idx x)) (cd (idx y)) := by
  have hx := x.g.isLt
  unfold ordc
  rw [crel_idx]
  have : cnt 6 x.g x.g x.fn y.fn = crel 6 0 (fun i => x.fn ((x.g.val + i) % 6)) (fun j => y.fn ((x.g.val + j) % 6)) := by
    refine cnt_rel hx hx (fun i hi j hj => ?_) x.fn y.fn
    have := geo6 _ hx _ hx i hi j hj
    rw [ite_eq_left (Nat.le_refl _), Nat.sub_self] at this; exact this
  rw [this]; unfold rel; rw [h]
end BookCrossing.K6.Exact
