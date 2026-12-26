import BookCrossing.K6.Exact.Lower
import BookCrossing.K6.Exact.Parts
import BookCrossing.K6.Exact.Drawings
import BookCrossing.Flag.Upper
/-!
# The 3-page crossing number of `K_{6,n}` for every `n`

Main result: `crossing_number_K6n_exact`. The proof does not use the certificates for `n ≥ 303` in `BookCrossing.K6`.

1. A drawing gives `n` types, numbers below 4374, such that the number of crossings is at least the total cost of the types (`Order`). The costs are invariant under rotations, reflection and permutations of the pages (`Cost`).
2. The energy of a set of `n` types is its cost minus `n (n - 3) / 2` (`Energy`). By averaging, every set with energy at most 1 arises from a single type by adding types one after the other such that the energy stays at most 1 (`Induct`).
3. The first search visits these sets, up to order and symmetry. It stops at sets that contain a good triple or a smaller set with negative energy, and at 339 sets with energy -1, which are listed in `LV`. All other sets have energy at least 0 (`Search`, `Sums`, `First`, `Dfs1`, `Sym`).
4. The second search visits all sets that contain one of the 339 sets and have energy at most 1 (`Dfs2`).
5. The least energy follows by induction on `n` (`Induct`): a good triple can be removed, and a smaller set with negative energy leads to one of the 339 sets.
6. For `n = 4` and `n = 5` the sets with energy -1 contain three vertices in one gap that cannot be ordered such that every pair has its least cost (`Lower`).
7. The kernel evaluates both searches (`Run`, `Parts`). This takes about four minutes.
8. The upper bounds come from explicit drawings (`Drawings`).
-/
namespace BookCrossing.K6.Exact
open BookCrossing

/-- the statement of the induction holds for all sets of types -/
theorem claim_all : ∀ (n : Nat) (T : List Nat), T.length = n → Rng T → Claim T := induct (all_cov (good_LV ranges) parts)

theorem square_mod (n : Nat) : n * n % 2 = n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.mul_mod, h]
theorem square (n : Nat) (hn : 2 ≤ n) : (n - 1) * (n - 2) + 3 * n = n * n + 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have e1 : k + 2 - 1 = k + 1 := rfl
  have e2 : k + 2 - 2 = k := rfl
  rw [e1, e2]; grind

/-- `lo'` for large `n` -/
theorem lo_large {n : Nat} (h : 19 ≤ n) : lo' n = if n % 3 = 0 then 1 else 2 := by
  unfold lo' lo
  rw [ite_eq_right (by omega), Check.ble_eq, Check.beq_eq, Check.ble_eq, Check.ble_eq, Check.ble_eq, Check.ble_eq, Check.beq_eq,
    decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega)]
  show (bif false then 2 else bif false then 1 else bif false then 0 else bif false then 1 else bif false then 0 else bif false then 1 else bif decide (n % 3 = 0) then 1 else 2) = _
  by_cases c : n % 3 = 0
  · rw [decide_eq_true c, ite_eq_left c]; rfl
  · rw [decide_eq_false c, ite_eq_right c]; rfl

/-- difference between the crossing number and the number of crossings of the drawings for all `n` -/
def gain (n : Nat) : Nat := if n = 10 ∨ n = 11 then 2 else if (4 ≤ n ∧ n ≤ 9) ∨ n = 13 ∨ n = 14 ∨ n = 16 ∨ n = 17 then 1 else 0

/-- the bound from `lower_drawing` in the form of the main result -/
theorem lower_exact {n c : Nat} (hn : 1 ≤ n) (h : (n : Int) * (n - 3) + 2 * (lo' n : Int) ≤ 2 * (c : Int) + 2) : 3 * ((n - 1) * (n - 2) / 6) ≤ c + gain n := by
  rcases Nat.lt_or_ge n 19 with h19 | h19
  · have small : ∀ n : Nat, n < 19 → 1 ≤ n → ((2 * (3 * ((n - 1) * (n - 2) / 6)) + 2 : Nat) : Int) ≤ (n : Int) * ((n : Int) - 3) + 2 * (lo' n : Int) + 2 * (gain n : Int) + 1 := by decide
    have := small n h19 hn
    omega
  · rw [lo_large h19] at h
    have h3 := square n (by omega)
    have h4 : (n : Int) * (n - 3) = n * n - 3 * n := by grind
    have h5 := square_mod n
    rw [h4] at h
    have e : ((n * n : Nat) : Int) = (n : Int) * n := by simp
    rw [← e] at h
    have h6 : 3 * ((n - 1) * (n - 2) / 6) ≤ c := by
      by_cases c3 : n % 3 = 0
      · rw [ite_eq_left c3] at h
        obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
        have h7 := square_mod k
        have e : 3 * k * (3 * k) = 9 * (k * k) := by grind
        rw [e] at h h3
        omega
      · rw [ite_eq_right c3] at h
        omega
    exact Nat.le_trans h6 (Nat.le_add_right _ _)

end Exact
open Exact

/-- The 3-page crossing number of `K_{6,n}` is `3 ⌊(n - 1) (n - 2) / 6⌋` minus 2 for `n = 10, 11`, minus 1 for `n = 4, ..., 9, 13, 14, 16, 17`, minus 0 for all other `n`. -/
theorem crossing_number_K6n_exact (n c : Nat) (h : IsBookCrossingNumber 6 n 3 c) :
    c + (if n = 10 ∨ n = 11 then 2 else if (4 ≤ n ∧ n ≤ 9) ∨ n = 13 ∨ n = 14 ∨ n = 16 ∨ n = 17 then 1 else 0) = 3 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨⟨D, hD⟩, hmin⟩ := h
  have h0 : c ≤ 3 * ((n - 1) * (n - 2) / 6) := Nat.le_trans (hmin (Flag.drawing 6 n)) (Flag.drawing_crossings 6 n)
  show c + gain n = _
  apply Nat.le_antisymm
  · -- drawings
    have up : ∀ (D' : BookDrawing 6 n 3) (v : Nat), crossings D' = v → c ≤ v := fun D' v e => e ▸ hmin D'
    by_cases c4 : n = 4; · subst c4; exact Nat.add_le_add_right (up _ _ d4) _
    by_cases c5 : n = 5; · subst c5; exact Nat.add_le_add_right (up _ _ d5) _
    by_cases c6 : n = 6; · subst c6; exact Nat.add_le_add_right (up _ _ d6) _
    by_cases c7 : n = 7; · subst c7; exact Nat.add_le_add_right (up _ _ d7) _
    by_cases c8 : n = 8; · subst c8; exact Nat.add_le_add_right (up _ _ d8) _
    by_cases c9 : n = 9; · subst c9; exact Nat.add_le_add_right (up _ _ d9) _
    by_cases c10 : n = 10; · subst c10; exact Nat.add_le_add_right (up _ _ d10) _
    by_cases c11 : n = 11; · subst c11; exact Nat.add_le_add_right (up _ _ d11) _
    by_cases c13 : n = 13; · subst c13; exact Nat.add_le_add_right (up _ _ d13) _
    by_cases c14 : n = 14; · subst c14; exact Nat.add_le_add_right (up _ _ d14) _
    by_cases c16 : n = 16; · subst c16; exact Nat.add_le_add_right (up _ _ d16) _
    by_cases c17 : n = 17; · subst c17; exact Nat.add_le_add_right (up _ _ d17) _
    have : gain n = 0 := by unfold gain; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [this]; exact h0
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; exact Nat.le_add_left 0 _
    · have := lower_drawing claim_all hn D
      rw [hD] at this
      exact lower_exact hn this
end BookCrossing.K6
