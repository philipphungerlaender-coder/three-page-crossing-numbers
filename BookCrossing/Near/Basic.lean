import BookCrossing.Check.Drawing
/-!
# Counting

Sums of natural numbers over `Fin n` and numbers of indices with a property.
-/
namespace BookCrossing.Struct
open BookCrossing

section
variable {n : Nat}
theorem sum_le {F G : Fin n → Nat} (h : ∀ i, F i ≤ G i) : sumFin n F ≤ sumFin n G := by
  unfold sumFin
  induction List.finRange n with
  | nil => exact Nat.le_refl 0
  | cons a L ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (h a) ih
theorem sum_mul (c : Nat) (F : Fin n → Nat) : sumFin n (fun i => c * F i) = c * sumFin n F := by
  unfold sumFin
  induction List.finRange n with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
theorem sum_mul_right (c : Nat) (F : Fin n → Nat) : sumFin n (fun i => F i * c) = sumFin n F * c := by
  rw [Nat.mul_comm, ← sum_mul]
  exact sumFin_congr fun i => Nat.mul_comm _ _
theorem sum_const (c : Nat) : sumFin n (fun _ => c) = n * c := by
  have h : ∀ L : List (Fin n), (L.map fun _ => c).sum = L.length * c := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  unfold sumFin
  rw [h, List.length_finRange]
theorem single_le (F : Fin n → Nat) (i : Fin n) : F i ≤ sumFin n F := by
  have h : ∀ L : List (Fin n), i ∈ L → F i ≤ (L.map F).sum := by
    intro L hi
    induction L with
    | nil => cases hi
    | cons a L ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.1 hi with rfl | hi
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih hi) (Nat.le_add_left _ _)
  exact h _ (List.mem_finRange i)
/-- an index where `F` is at most its mean value -/
theorem exists_le_mean (F : Fin n → Nat) (hn : 0 < n) : ∃ i, n * F i ≤ sumFin n F := by
  refine Classical.byContradiction fun h => ?_
  have h1 : ∀ i, sumFin n F + 1 ≤ n * F i := fun i => Nat.lt_of_not_le fun k => h ⟨i, k⟩
  have h2 := sum_le h1
  rw [sum_const, sum_mul] at h2
  have h3 := Nat.le_of_mul_le_mul_left h2 hn
  omega
end

/-! ## Numbers of indices -/
open Classical in
/-- number of indices with the property `p` -/
noncomputable def cn {n : Nat} (p : Fin n → Prop) : Nat := sumFin n fun i => if p i then 1 else 0
section
variable {n : Nat} {p q : Fin n → Prop}
theorem cn_mono (h : ∀ i, p i → q i) : cn p ≤ cn q := by
  refine sum_le fun i => ?_
  by_cases hp : p i
  · simp [hp, h i hp]
  · simp [hp]
theorem cn_congr (h : ∀ i, p i ↔ q i) : cn p = cn q := Nat.le_antisymm (cn_mono fun i => (h i).1) (cn_mono fun i => (h i).2)
theorem cn_split (p q : Fin n → Prop) : cn p = cn (fun i => p i ∧ q i) + cn fun i => p i ∧ ¬ q i := by
  unfold cn
  rw [← sumFin_add]
  refine sumFin_congr fun i => ?_
  by_cases hp : p i <;> by_cases hq : q i <;> simp [hp, hq]
theorem cn_true : cn (fun _ : Fin n => True) = n := by
  unfold cn; simp [sum_const]
theorem cn_not (p : Fin n → Prop) : cn p + cn (fun i => ¬ p i) = n := by
  have h := cn_split (fun _ : Fin n => True) p
  rw [cn_true] at h
  rw [cn_congr (p := p) (q := fun i => True ∧ p i) fun i => by simp, cn_congr (p := fun i => ¬ p i) (q := fun i => True ∧ ¬ p i) fun i => by simp]
  exact h.symm
theorem cn_le (p : Fin n → Prop) : cn p ≤ n := by have := cn_not p; omega
theorem cn_or (p q : Fin n → Prop) : cn (fun i => p i ∨ q i) ≤ cn p + cn q := by
  have h1 := cn_split (fun i => p i ∨ q i) p
  have h2 : cn (fun i => (p i ∨ q i) ∧ p i) ≤ cn p := cn_mono fun i h => h.2
  have h3 : cn (fun i => (p i ∨ q i) ∧ ¬ p i) ≤ cn q := cn_mono fun i h => h.1.resolve_left h.2
  omega
theorem cn_pos {i : Fin n} (h : p i) : 0 < cn p := by
  unfold cn
  refine Nat.lt_of_lt_of_le ?_ (single_le _ i)
  simp [h]
theorem cn_exists (h : 0 < cn p) : ∃ i, p i := by
  refine Classical.byContradiction fun k => ?_
  have : cn p ≤ cn (fun _ : Fin n => ¬ True) := cn_mono fun i hi => absurd ⟨i, hi⟩ k
  have h2 := cn_not fun _ : Fin n => True
  rw [cn_true] at h2
  omega
/-- more indices with `p` than with `q` -/
theorem cn_exists_not (h : cn q < cn p) : ∃ i, p i ∧ ¬ q i := by
  refine cn_exists ?_
  have h1 := cn_split p q
  have h2 : cn (fun i => p i ∧ q i) ≤ cn q := cn_mono fun i h => h.2
  omega
/-- double counting -/
theorem cn_comm {m n : Nat} (r : Fin m → Fin n → Prop) : sumFin m (fun i => cn (r i)) = sumFin n fun j => cn fun i => r i j := by
  unfold cn; exact sumFin_comm _ _ _
theorem markov (F : Fin n → Nat) (t : Nat) : cn (fun i => t ≤ F i) * t ≤ sumFin n F := by
  unfold cn
  rw [← sum_mul_right]
  refine sum_le fun i => ?_
  by_cases h : t ≤ F i
  · simp [h]
  · simp [h]
/-- sum over a part -/
theorem sum_ge (F : Fin n → Nat) (t : Nat) (h : ∀ i, p i → t ≤ F i) : cn p * t ≤ sumFin n F := Nat.le_trans (Nat.mul_le_mul_right t (cn_mono h)) (markov F t)
/-- an index with the property `p` and the smallest value of `F` -/
theorem exists_min (F : Fin n → Nat) (h : ∃ i, p i) : ∃ i, p i ∧ ∀ j, p j → F i ≤ F j := by
  have key : ∀ k : Nat, ∀ i, p i → F i ≤ k → ∃ i, p i ∧ ∀ j, p j → F i ≤ F j := by
    intro k
    induction k with
    | zero => exact fun i hi h0 => ⟨i, hi, fun j _ => by omega⟩
    | succ k ih =>
      intro i hi hk
      by_cases hj : ∃ j, p j ∧ F j < F i
      · obtain ⟨j, hj, hlt⟩ := hj
        exact ih j hj (by omega)
      · exact ⟨i, hi, fun j hpj => Nat.le_of_not_lt fun hlt => hj ⟨j, hpj, hlt⟩⟩
  obtain ⟨i, hi⟩ := h
  exact key _ i hi (Nat.le_refl _)
theorem cn_eq (i : Fin n) : cn (fun j => j = i) = 1 := by
  have h1 : ∀ L : List (Fin n), L.Nodup → i ∈ L → (L.map fun j => if j = i then 1 else 0).sum = 1 := by
    intro L
    induction L with
    | nil => intro _ h; cases h
    | cons a L ih =>
      intro hn hi
      have ha := List.nodup_cons.1 hn
      simp only [List.map_cons, List.sum_cons]
      by_cases e : a = i
      · subst e
        have : (L.map fun j => if j = a then 1 else 0).sum = 0 := by
          have h2 : ∀ M : List (Fin n), a ∉ M → (M.map fun j => if j = a then 1 else 0).sum = 0 := by
            intro M hM
            induction M with
            | nil => rfl
            | cons b M ih2 =>
              have hb : ¬ b = a := fun e => hM (e ▸ List.mem_cons_self)
              have hc : a ∉ M := fun h => hM (List.mem_cons_of_mem _ h)
              simp only [List.map_cons, List.sum_cons, ih2 hc, ite_eq_right hb]
          exact h2 L ha.1
        simp [this]
      · have hi' : i ∈ L := (List.mem_cons.1 hi).resolve_left (Ne.symm e)
        simp [e, ih ha.2 hi']
  unfold cn sumFin
  have h2 := h1 (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i)
  refine Eq.trans ?_ h2
  congr 2
  funext j
  by_cases h : j = i <;> simp [h]
/-- a part with exactly `k` elements -/
theorem exists_part (k : Nat) (h : k ≤ cn p) : ∃ q : Fin n → Prop, (∀ i, q i → p i) ∧ cn q = k := by
  have key : ∀ d (p : Fin n → Prop), cn p = k + d → ∃ q : Fin n → Prop, (∀ i, q i → p i) ∧ cn q = k := by
    intro d
    induction d with
    | zero => exact fun p hp => ⟨p, fun _ h => h, hp⟩
    | succ d ih =>
      intro p hp
      obtain ⟨i, hi⟩ := cn_exists (p := p) (by omega)
      have h1 := cn_split p fun j => j = i
      have h2 : cn (fun j => p j ∧ j = i) = 1 := by
        rw [← cn_eq i]
        exact cn_congr fun j => ⟨fun h => h.2, fun h => ⟨h ▸ hi, h⟩⟩
      obtain ⟨q, hq, hk⟩ := ih (fun j => p j ∧ ¬ j = i) (by omega)
      exact ⟨q, fun j hj => (hq j hj).1, hk⟩
  exact key (cn p - k) p (by omega)
end
end BookCrossing.Struct
