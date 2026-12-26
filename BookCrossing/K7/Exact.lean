import BookCrossing.Check.Six
import BookCrossing.K7.Value
import BookCrossing.K7.Main
/-! The 3-page crossing number of `K_{7,n}`: an upper bound for all `n`, which is attained for all large `n`. -/
namespace BookCrossing.K7
open BookCrossing BookCrossing.Check

/-- crossings of two vertices of the six types -/
def c7 (x y : Nat) : Nat := ([[5, 3, 0, 0, 0, 0], [3, 5, 1, 0, 1, 1], [0, 1, 5, 3, 1, 1], [0, 0, 3, 5, 0, 1], [0, 1, 1, 0, 5, 4], [0, 1, 1, 1, 4, 5]].getD (min x 6) []).getD (min y 6) 0
theorem c7_symm (x y : Nat) : c7 x y = c7 y x := by
  have h : ∀ x, x < 7 → ∀ y, y < 7 → c7 x y = c7 y x := by decide +kernel
  have h1 := h (min x 6) (by omega) (min y 6) (by omega)
  unfold c7 at h1 ⊢
  rwa [Nat.min_assoc, Nat.min_assoc, Nat.min_self] at h1
theorem val_eq (x0 x1 x2 x3 x4 x5 : Nat) : Six.val c7 x0 x1 x2 x3 x4 x5 = val x0 x1 x2 x3 x4 x5 := by
  simp [Six.val, val, c7]; omega
theorem plan_cost : ∀ x, x < 6 → ∀ y, y < 6 → plan.cost x y = c7 x y := by decide +kernel

/-- For every `n` there is a drawing with at most `formula n` crossings. -/
theorem exists_drawing (n : Nat) : ∃ D : BookDrawing 7 n 3, (crossings D : Int) ≤ formula n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; exact ⟨plan.drawing 0, by decide +kernel⟩
  · have h1 := mu_sum n
    obtain ⟨D, hD⟩ := Six.drawing (by decide) plan rfl (by decide +kernel) c7 c7_symm plan_cost (mu n 0) (mu n 1) (mu n 2) (mu n 3) (mu n 4) (mu n 5) (by omega)
    rw [val_eq] at hD
    have h2 := val_mu n
    rw [← hD] at h2
    revert D
    rw [h1]
    exact fun D _ h2 => ⟨D, h2⟩

/-- Upper bound for all `n` -/
theorem upper_formula (n c : Nat) (h : IsBookCrossingNumber 7 n 3 c) :
    (c : Int) ≤ formula n := by
  obtain ⟨D, hD⟩ := exists_drawing n
  exact Int.le_trans (Int.ofNat_le.mpr (h.2 D)) hD

/-- The 3-page crossing number `c` of `K_{7,n}` satisfies `(1581 n² - 20622 n) / 1964 ≤ c ≤ formula n`. -/
theorem crossing_number_K7n (n c : Nat) (h : IsBookCrossingNumber 7 n 3 c) : 1581 * (n * n) ≤ 1964 * c + 20622 * n ∧ (c : Int) ≤ formula n :=
  ⟨(bounds_K7n n c h).1, upper_formula n c h⟩

/-- the six types -/
def typ (i : Nat) : Ty 7 := [mk 2 2 0 0 1 1 1 2, mk 2 2 0 0 1 1 2 2, mk 3 0 0 1 1 2 2 2, mk 3 0 0 1 1 2 2 0, mk 6 1 1 2 0 0 2 1].getD i (mk 6 0 1 2 0 0 2 1)
theorem typ_co : ∀ x, x < 6 → ∀ y, y < 6 → Ty.co (typ x) (typ y) = c7 x y := by decide +kernel

theorem exact_of_core (H : ∃ N : Nat, ∀ T : List (Ty 7), N ≤ T.length → ∃ T' : List (Ty 7), T'.length = T.length ∧ (∀ t, t ∈ T' → t ∈ [typ 0, typ 1, typ 2, typ 3, typ 4, typ 5]) ∧ pairs Six.Fo T' ≤ pairs Six.Fo T) :
    ∃ N : Nat, ∀ n c : Nat, N ≤ n → IsBookCrossingNumber 7 n 3 c → (c : Int) = formula n := by
  obtain ⟨N, hN⟩ := Six.lower_of_core (by decide) typ c7 c7_symm typ_co H
  refine ⟨N, fun n c hn h => Int.le_antisymm (upper_formula n c h) ?_⟩
  obtain ⟨⟨D, hD⟩, _⟩ := h
  obtain ⟨x0, x1, x2, x3, x4, x5, h1, h2⟩ := hN n D (by omega)
  rw [val_eq] at h2
  have h3 := formula_le x0 x1 x2 x3 x4 x5
  rw [h1] at h3
  rw [← hD]
  exact Int.le_trans h3 (Int.ofNat_le.mpr h2)
end BookCrossing.K7
