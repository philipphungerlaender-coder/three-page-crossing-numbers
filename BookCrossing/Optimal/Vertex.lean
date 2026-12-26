import BookCrossing.Optimal.Line
/-! # A vertex with few crossings lies almost as in the normal drawing -/
namespace BookCrossing.Stable.Star
open BookCrossing
theorem icF : ic False = 0 := ic_false id
theorem icT : ic True = 1 := ic_true trivial
namespace Line
section
variable {M N : Nat} (X : Line M N)

/-- sizes of the groups of the two parts -/
noncomputable def gM (i : Nat) : Int := Su fun s => ic (X.τ s / 2 % 3 = i)
noncomputable def gN (j : Nat) : Int := Su fun w => ic (X.σ w / 2 % 3 = j)

variable (q : Fin N) (hq : ∀ s, ¬ X.ivL q s)
theorem y_def (s : Fin M) : (X.data q hq).y s = if X.τ s = X.σ q + 1 ∧ X.Q s < X.P q then 3 else X.nb q s := rfl
theorem z_def (w : Fin N) : (X.data q hq).z w = if w = q then 4 else if X.σ w % 6 = X.σ q % 6 then (if X.left q w then 0 else 3) else (X.σ w + 6 - X.σ q) / 2 % 3 := rfl
theorem d_def (s : Fin M) : (X.data q hq).d s = (X.pg q s + 2 * X.σ q) % 3 := rfl
theorem nb_lt (s : Fin M) : X.nb q s < 3 := by unfold nb; omega

theorem y_cases (s : Fin M) : (X.ivR q s ∧ (X.data q hq).y s = 3 ∧ X.nb q s = 0) ∨ (¬ X.ivR q s ∧ (X.data q hq).y s = X.nb q s) := by
  rw [y_def]
  by_cases h : X.τ s = X.σ q + 1 ∧ X.Q s < X.P q
  · rw [ite_eq_left h]; exact Or.inl ⟨h, rfl, by unfold nb; omega⟩
  · rw [ite_eq_right h]; exact Or.inr ⟨h, rfl⟩
theorem off_iff (s : Fin M) : X.off q s ↔ (X.data q hq).d s ≠ X.nb q s := by
  rw [d_def]
  have b1 := X.hσ q; have b3 := X.hτ s; have b4 := X.par q s; have p := X.hpg q s
  unfold off nb
  omega
theorem nb_iff (s : Fin M) (j : Nat) (hj : j < 3) : X.nb q s = j ↔ X.τ s / 2 % 3 = (j + (X.σ q + 1) / 2) % 3 := by
  have b1 := X.hσ q; have b3 := X.hτ s; have b4 := X.par q s
  unfold nb
  omega

theorem A3_eq : (X.data q hq).A 3 = Su fun s => ic (X.ivR q s ∨ X.ivL q s) := Su_ext fun s => ic_congr (by
  have h := X.y_cases q hq s; have h2 := X.nb_lt q s; have h3 := hq s
  constructor
  · intro h4; rcases h with h | h
    · exact Or.inl h.1
    · omega
  · intro h4; rcases h with h | h
    · exact h.2.1
    · rcases h4 with h4 | h4
      · exact absurd h4 h.1
      · exact absurd h4 h3)
theorem A03_eq : (X.data q hq).A 0 + (X.data q hq).A 3 = X.gM ((0 + (X.σ q + 1) / 2) % 3) := by
  unfold Data.A gM
  rw [← Su_add]
  refine Su_ext fun s => ?_
  rw [← ic_congr (X.nb_iff q s 0 (by omega))]
  have h := X.y_cases q hq s; have h2 := X.nb_lt q s
  rcases h with ⟨_, h, h'⟩ | ⟨_, h⟩
  · rw [h, ic_true h', ic_false (by omega), ic_true rfl]; rfl
  · rw [h, ic_false (p := X.nb q s = 3) (by omega), Int.add_zero]
theorem A1_eq : (X.data q hq).A 1 = X.gM ((1 + (X.σ q + 1) / 2) % 3) := Su_ext fun s => ic_congr (by
  rw [← X.nb_iff q s 1 (by omega)]; have h := X.y_cases q hq s; omega)
theorem A2_eq : (X.data q hq).A 2 = X.gM ((2 + (X.σ q + 1) / 2) % 3) := Su_ext fun s => ic_congr (by
  rw [← X.nb_iff q s 2 (by omega)]; have h := X.y_cases q hq s; omega)
theorem A_sum : (X.data q hq).A 0 + (X.data q hq).A 3 + (X.data q hq).A 1 + (X.data q hq).A 2 = M := by
  unfold Data.A
  rw [← Su_add, ← Su_add, ← Su_add, ← Int.one_mul (M : Int), ← Su_const]
  refine Su_ext fun s => ?_
  have h := (X.data q hq).hy s
  rcases (by omega : (X.data q hq).y s = 0 ∨ (X.data q hq).y s = 1 ∨ (X.data q hq).y s = 2 ∨ (X.data q hq).y s = 3) with h | h | h | h <;>
    rw [h] <;> simp only [icT, icF, Nat.reduceEqDiff] <;> rfl

theorem par2 (w w' : Fin N) : (M ≠ 0) → X.σ w % 2 = X.σ w' % 2 := fun hM => by
  have h1 := X.par w ⟨0, by omega⟩; have h2 := X.par w' ⟨0, by omega⟩; omega
theorem z_cases (hM : M ≠ 0) (w : Fin N) : (w = q ∧ (X.data q hq).z w = 4) ∨
    (w ≠ q ∧ X.σ w / 2 % 3 = X.σ q / 2 % 3 ∧ X.left q w ∧ ¬ X.left w q ∧ (X.data q hq).z w = 0) ∨
    (w ≠ q ∧ X.σ w / 2 % 3 = X.σ q / 2 % 3 ∧ ¬ X.left q w ∧ (X.data q hq).z w = 3) ∨
    (w ≠ q ∧ X.σ w / 2 % 3 = (X.σ q / 2 + 1) % 3 ∧ ¬ X.left q w ∧ ¬ X.left w q ∧ (X.data q hq).z w = 1) ∨
    (w ≠ q ∧ X.σ w / 2 % 3 = (X.σ q / 2 + 2) % 3 ∧ ¬ X.left q w ∧ ¬ X.left w q ∧ (X.data q hq).z w = 2) := by
  rw [z_def]
  have b1 := X.hσ q; have b2 := X.hσ w; have b3 := X.par2 w q hM
  by_cases hw : w = q
  · rw [ite_eq_left hw]; exact Or.inl ⟨hw, rfl⟩
  · rw [ite_eq_right hw]
    by_cases c : X.σ w % 6 = X.σ q % 6
    · rw [ite_eq_left c]
      by_cases l : X.left q w
      · rw [ite_eq_left l]
        exact Or.inr (Or.inl ⟨hw, by omega, l, by unfold left at l ⊢; omega, rfl⟩)
      · rw [ite_eq_right l]
        exact Or.inr (Or.inr (Or.inl ⟨hw, by omega, l, rfl⟩))
    · rw [ite_eq_right c]
      have l1 : ¬ X.left q w := by unfold left; omega
      have l2 : ¬ X.left w q := by unfold left; omega
      rcases (by omega : (X.σ w + 6 - X.σ q) / 2 % 3 = 1 ∨ (X.σ w + 6 - X.σ q) / 2 % 3 = 2) with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hw, by omega, l1, l2, h⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hw, by omega, l1, l2, h⟩)))
theorem B03_eq (hM : M ≠ 0) : (X.data q hq).B 0 + (X.data q hq).B 3 + 1 = X.gN (X.σ q / 2 % 3) := by
  unfold Data.B gN
  rw [← Su_one q, ← Su_add, ← Su_add]
  refine Su_ext fun w => ?_
  rcases X.z_cases q hq hM w with ⟨h1, h⟩ | ⟨h1, h2, _, _, h⟩ | ⟨h1, h2, _, h⟩ | ⟨h1, h2, _, _, h⟩ | ⟨h1, h2, _, _, h⟩
  · rw [h, ic_true (p := q = w) h1.symm, h1, ic_true (p := X.σ q / 2 % 3 = X.σ q / 2 % 3) rfl]; simp only [icF, Nat.reduceEqDiff]; rfl
  · rw [h, ic_false (p := q = w) fun h3 => h1 h3.symm, ic_true h2]; simp only [icT, icF, Nat.reduceEqDiff]; rfl
  · rw [h, ic_false (p := q = w) fun h3 => h1 h3.symm, ic_true h2]; simp only [icT, icF, Nat.reduceEqDiff]; rfl
  · rw [h, ic_false (p := q = w) fun h3 => h1 h3.symm, ic_false (p := X.σ w / 2 % 3 = X.σ q / 2 % 3) (by omega)]; simp only [icF, Nat.reduceEqDiff]; rfl
  · rw [h, ic_false (p := q = w) fun h3 => h1 h3.symm, ic_false (p := X.σ w / 2 % 3 = X.σ q / 2 % 3) (by omega)]; simp only [icF, Nat.reduceEqDiff]; rfl
theorem B1_eq (hM : M ≠ 0) : (X.data q hq).B 1 = X.gN ((X.σ q / 2 + 1) % 3) := Su_ext fun w => ic_congr (by
  rcases X.z_cases q hq hM w with ⟨h1, h⟩ | ⟨h1, h2, _, _, h⟩ | ⟨h1, h2, _, h⟩ | ⟨h1, h2, _, _, h⟩ | ⟨h1, h2, _, _, h⟩
  · rw [h, h1]; omega
  all_goals omega)
theorem B2_eq (hM : M ≠ 0) : (X.data q hq).B 2 = X.gN ((X.σ q / 2 + 2) % 3) := Su_ext fun w => ic_congr (by
  rcases X.z_cases q hq hM w with ⟨h1, h⟩ | ⟨h1, h2, _, _, h⟩ | ⟨h1, h2, _, h⟩ | ⟨h1, h2, _, _, h⟩ | ⟨h1, h2, _, _, h⟩
  · rw [h, h1]; omega
  all_goals omega)
theorem left_irrefl : ¬ X.left q q := by unfold left; omega
theorem B0_ge (hM : M ≠ 0) : (Su fun w => ic (X.left q w)) ≤ (X.data q hq).B 0 := Su_mono fun w => ic_mono (by
  intro l
  rcases X.z_cases q hq hM w with ⟨h1, h⟩ | ⟨h1, h2, _, _, h⟩ | ⟨h1, h2, l1, h⟩ | ⟨h1, h2, l1, _, h⟩ | ⟨h1, h2, l1, _, h⟩
  · subst h1; exact absurd l (X.left_irrefl w)
  · exact h
  all_goals exact absurd l l1)
theorem B3_ge (hM : M ≠ 0) : (Su fun w => ic (X.left w q)) ≤ (X.data q hq).B 3 := Su_mono fun w => ic_mono (by
  intro l
  rcases X.z_cases q hq hM w with ⟨h1, h⟩ | ⟨h1, h2, _, l1, h⟩ | ⟨h1, h2, _, h⟩ | ⟨h1, h2, _, l1, h⟩ | ⟨h1, h2, _, l1, h⟩
  · subst h1; exact absurd l (X.left_irrefl w)
  · exact absurd l l1
  · exact h
  all_goals exact absurd l l1)
theorem wrong1 : (Su fun s => ic (X.nb q s = 1 ∧ X.off q s)) = (X.data q hq).y0 + (X.data q hq).y2 := by
  unfold Data.y0 Data.y2
  rw [← Su_add]
  refine Su_ext fun s => ?_
  have h := X.y_cases q hq s; have h1 := X.off_iff q hq s; have h2 := (X.data q hq).hd s; have h3 := X.nb_lt q s
  by_cases h4 : X.nb q s = 1
  · have h5 : (X.data q hq).y s = 1 := by omega
    rcases (by omega : (X.data q hq).d s = 0 ∨ (X.data q hq).d s = 1 ∨ (X.data q hq).d s = 2) with h6 | h6 | h6
    · rw [ic_true ⟨h4, h1.2 (by omega)⟩, ic_true ⟨h5, h6⟩, ic_false (by omega)]; rfl
    · rw [ic_false fun h7 => h1.1 h7.2 (by omega), ic_false (by omega), ic_false (by omega)]; rfl
    · rw [ic_true ⟨h4, h1.2 (by omega)⟩, ic_true (p := (X.data q hq).y s = 1 ∧ (X.data q hq).d s = 2) ⟨h5, h6⟩, ic_false (by omega)]; rfl
  · rw [ic_false fun h7 => h4 h7.1, ic_false (by omega), ic_false (by omega)]; rfl
theorem wrong0 : (Su fun s => ic (X.nb q s = 0 ∧ X.off q s)) ≤ (X.data q hq).x0 + (X.data q hq).A 3 := by
  unfold Data.x0 Data.A
  rw [← Su_add]
  refine Su_mono fun s => ?_
  have h := X.y_cases q hq s; have h1 := X.off_iff q hq s
  rcases ic_or (X.nb q s = 0 ∧ X.off q s) with ⟨⟨h2, h3⟩, h4⟩ | ⟨h2, h4⟩
  · rw [h4]
    have h5 := h1.1 h3
    rcases h with ⟨_, h, _⟩ | ⟨_, h⟩
    · rw [ic_true (p := (X.data q hq).y s = 3) h]; have := ic_nonneg ((X.data q hq).y s = 0 ∧ (X.data q hq).d s ≠ 0); omega
    · rw [ic_true (p := (X.data q hq).y s = 0 ∧ (X.data q hq).d s ≠ 0) ⟨by omega, by omega⟩]; have := ic_nonneg ((X.data q hq).y s = 3); omega
  · rw [h4]; exact Int.add_nonneg (ic_nonneg _) (ic_nonneg _)
theorem wrong2 : (Su fun s => ic (X.nb q s = 2 ∧ X.off q s)) = (X.data q hq).z2 := Su_ext fun s => ic_congr (by
  have h := X.y_cases q hq s; have h1 := X.off_iff q hq s
  constructor
  · intro ⟨h2, h3⟩; have := h1.1 h3; omega
  · intro ⟨h2, h3⟩; exact ⟨by omega, h1.2 (by omega)⟩)
end
end Line
end BookCrossing.Stable.Star
