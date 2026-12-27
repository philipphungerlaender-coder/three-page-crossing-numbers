import BookCrossing.Order.Pages
/-! # An order given by the numbers of a-vertices before all positions -/
namespace BookCrossing.Order

theorem ivt {f : Nat → Nat} (hs : ∀ t, f (t + 1) = f t ∨ f (t + 1) = f t + 1) {a : Nat} (h0 : f 0 ≤ a) : ∀ N, a < f N → ∃ t, f t = a ∧ f (t + 1) = a + 1
  | 0, h => absurd h (by omega)
  | N + 1, h => by
    by_cases h1 : a < f N
    · exact ivt hs h0 N h1
    · rcases hs N with h2 | h2
      · omega
      · exact ⟨N, by omega, by omega⟩
theorem step_mono {f : Nat → Nat} (hs : ∀ t, f (t + 1) = f t ∨ f (t + 1) = f t + 1) {t t' : Nat} (h : t ≤ t') : f t ≤ f t' := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step t' _ ih => rcases hs t' with h | h <;> (show f t ≤ f (t' + 1)) <;> omega
theorem step_unique {f : Nat → Nat} (hs : ∀ t, f (t + 1) = f t ∨ f (t + 1) = f t + 1) {a t t' : Nat} (h : f t = a ∧ f (t + 1) = a + 1) (h' : f t' = a ∧ f (t' + 1) = a + 1) : t = t' := by
  rcases Nat.lt_trichotomy t t' with h1 | h1 | h1
  · have := step_mono hs (show t + 1 ≤ t' from h1); omega
  · exact h1
  · have := step_mono hs (show t' + 1 ≤ t from h1); omega
theorem Circ.of_count {m n : Nat} (hm : 0 < m) (hn : 0 < n) (c : Nat → Nat) (h0 : c 0 = 0) (hs : ∀ t, c (t + 1) = c t ∨ c (t + 1) = c t + 1) (hp : ∀ t, c (t + (m + n)) = c t + m) :
    ∃ K : Circ m n, K.c = c := by
  have hle : ∀ t, c t ≤ t := fun t => by
    induction t with
    | zero => omega
    | succ t ih => rcases hs t with h | h <;> omega
  have hs' : ∀ t, (t + 1 - c (t + 1)) = t - c t ∨ (t + 1 - c (t + 1)) = t - c t + 1 := fun t => by
    have := hle t; rcases hs t with h | h <;> omega
  have hmul : ∀ j, c ((m + n) * j) = m * j := fun j => by
    induction j with
    | zero => exact h0
    | succ j ih => rw [Nat.mul_succ, hp, ih, Nat.mul_succ]
  have ha : ∀ a, ∃ t, c t = a ∧ c (t + 1) = a + 1 := fun a => ivt hs (by omega) ((m + n) * (a + 1)) (by
    rw [hmul]; have := Nat.mul_le_mul_right (a + 1) (show 1 ≤ m from hm); omega)
  have hb : ∀ b, ∃ t, t - c t = b ∧ (t + 1) - c (t + 1) = b + 1 := fun b => ivt (f := fun t => t - c t) hs' (by simp [h0]) ((m + n) * (b + 1)) (by
    rw [hmul, Nat.add_mul, Nat.add_sub_cancel_left]; have := Nat.mul_le_mul_right (b + 1) (show 1 ≤ n from hn); omega)
  exact ⟨{ c := c, d := fun t => t - c t, pa := fun a => Classical.choose (ha a), pb := fun b => Classical.choose (hb b), tot := fun t => by have := hle t; omega
           step := fun t => by
             have := hle t
             rcases hs t with h | h
             · exact Or.inr ⟨by omega, step_unique (f := fun t => t - c t) hs' (Classical.choose_spec (hb (t - c t))) ⟨rfl, by omega⟩⟩
             · exact Or.inl ⟨h, step_unique hs (Classical.choose_spec (ha (c t))) ⟨rfl, h⟩⟩
           c_pa := fun a => Classical.choose_spec (ha a), d_pb := fun b => Classical.choose_spec (hb b), c_per := hp }, rfl⟩
end BookCrossing.Order
