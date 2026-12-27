import BookCrossing.Ratio.Defs
import BookCrossing.Ratio.Count
/-!
# For all `k` and `l` there is a drawing that saves `w m n k l` crossings
-/
namespace BookCrossing.Ratio
open BookCrossing BookCrossing.Check BookCrossing.Num BookCrossing.Blocks

theorem half_tri (t a : Int) (h : 2 * t + a = a * a) : (3 * a + 1 - 1) * (3 * a + 1 - 2) / 6 = 3 * t + a := by
  have e : (3 * a + 1 - 1) * (3 * a + 1 - 2) = (3 * t + a) * 6 := by grind
  rw [e]; exact Int.mul_ediv_cancel _ (by omega)
theorem half_tri0 (t a : Int) (h : 2 * t + a = a * a) : (3 * a - 1) * (3 * a - 2) / 6 = 3 * t := by
  have e : (3 * a - 1) * (3 * a - 2) = 2 + (3 * t) * 6 := by grind
  rw [e, Int.add_mul_ediv_right _ _ (by omega)]; omega
theorem half_tri2 (t a : Int) (h : 2 * t + a = a * a) : (3 * a + 2 - 1) * (3 * a + 2 - 2) / 6 = 3 * t + 2 * a := by
  have e : (3 * a + 2 - 1) * (3 * a + 2 - 2) = (3 * t + 2 * a) * 6 := by grind
  rw [e]; exact Int.mul_ediv_cancel _ (by omega)

/-- the number of further wrong edges -/
theorem bonus_zero (k : Nat) : ∃ z, z ≤ k ∧ (z + 1 ≤ k ∨ z = 0) ∧ (bonus 0 k : Int) = k * z - (1 + (0 : Nat)) * (tri z + z) := by
  rcases k with _ | k
  · exact ⟨0, by omega, by omega, rfl⟩
  · refine ⟨k, by omega, by omega, ?_⟩
    have h := tri_two k
    have e : (k + 1) * (k + 1 - 1) = 2 * (tri k + k) := by rw [Nat.add_sub_cancel]; grind
    have e2 : bonus 0 (k + 1) = tri k + k := by
      show (k + 1) * (k + 1 - 1) / 2 = _
      rw [e]; exact Nat.mul_div_cancel_left _ (by omega)
    rw [e2]
    have h' : 2 * (tri k : Int) + k = k * k := by exact_mod_cast h
    push_cast; grind
theorem bonus_one (k : Nat) : ∃ z, z ≤ k ∧ (z + 1 ≤ k ∨ z = 0) ∧ (bonus 1 k : Int) = k * z - (1 + (1 : Nat)) * (tri z + z) := by
  rcases k with _ | k
  · exact ⟨0, by omega, by omega, rfl⟩
  · refine ⟨k / 2, by omega, by omega, ?_⟩
    have h := tri_two (k / 2)
    have h' : 2 * (tri (k / 2) : Int) + (k / 2 : Nat) = (k / 2 : Nat) * (k / 2 : Nat) := by exact_mod_cast h
    have e0 : bonus 1 (k + 1) = k * k / 4 := by show (k + 1 - 1) * (k + 1 - 1) / 4 = _; rw [Nat.add_sub_cancel]
    rcases (by omega : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1) with g | g
    · have e : k * k / 4 = k / 2 * (k / 2) := by
        have : k * k = 4 * (k / 2 * (k / 2)) := by
          generalize k / 2 = q at *; subst g; grind
        rw [this]; exact Nat.mul_div_cancel_left _ (by omega)
      rw [e0, e]
      generalize k / 2 = q at *; subst g; push_cast; grind
    · have e : k * k / 4 = k / 2 * (k / 2) + k / 2 := by
        have : k * k = 1 + 4 * (k / 2 * (k / 2) + k / 2) := by
          generalize k / 2 = q at *; subst g; grind
        rw [this, Nat.add_mul_div_left _ _ (by omega)]
        omega
      rw [e0, e]
      generalize k / 2 = q at *; subst g; push_cast; grind

/-- **Upper bound** for all `4 ≤ m ≤ n` with `m % 3 = 1` and all `k, l ≤ m / 3`. -/
theorem upper_corners (m n k l : Nat) (hm : m % 3 = 1) (h4 : 4 ≤ m) (hk : k ≤ m / 3) (hl : l ≤ m / 3) (hmn : m ≤ n) :
    ∃ D : BookDrawing m n 3, (crossings D : Int) + w m n k l ≤ (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨a, rfl⟩ : ∃ a, m = 3 * a + 1 := ⟨m / 3, by omega⟩
  have ha : (3 * a + 1) / 3 = a := by omega
  have ta : 2 * (tri a : Int) + a = a * a := by exact_mod_cast tri_two a
  have ma : ((3 * a + 1 : Nat) : Int) = 3 * a + 1 := by push_cast; rfl
  unfold w
  rw [ha, ma, half_tri _ _ ta]
  dsimp only
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with r | r | r
  · obtain ⟨A, rfl⟩ : ∃ A, n = 3 * A := ⟨n / 3, by omega⟩
    have hA : 3 * A / 3 = A := by omega
    have tA : 2 * (tri A : Int) + A = A * A := by exact_mod_cast tri_two A
    have mA : ((3 * A : Nat) : Int) = 3 * A := by push_cast; rfl
    rw [hA, mA, half_tri0 _ _ tA, ite_eq_left r]
    obtain ⟨z, z1, z2, z3⟩ := bonus_zero k
    obtain ⟨y, y1, y2, y3⟩ := bonus_zero l
    rcases Nat.le_total (bonus 0 l) (bonus 0 k) with g | g
    · obtain ⟨D, hD⟩ := exists_drawing a A 0 0 k l z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨D, ?_⟩
      rw [Nat.max_eq_left g, hD, z3]
      push_cast
      grind
    · obtain ⟨D, hD⟩ := exists_drawing a A 0 0 l k y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨D, ?_⟩
      rw [Nat.max_eq_right g, hD, y3]
      push_cast
      grind
  · obtain ⟨A, rfl⟩ : ∃ A, n = 3 * A + 1 := ⟨n / 3, by omega⟩
    have hA : (3 * A + 1) / 3 = A := by omega
    have tA : 2 * (tri A : Int) + A = A * A := by exact_mod_cast tri_two A
    have mA : ((3 * A + 1 : Nat) : Int) = 3 * A + 1 := by push_cast; rfl
    rw [hA, mA, half_tri _ _ tA, ite_eq_right (by omega), ite_eq_left r]
    obtain ⟨z, z1, z2, z3⟩ := bonus_one k
    obtain ⟨y, y1, y2, y3⟩ := bonus_zero l
    rcases Nat.le_total (bonus 0 l) (bonus 1 k) with g | g
    · obtain ⟨D, hD⟩ := exists_drawing a A 1 0 k l z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨D, ?_⟩
      rw [Nat.max_eq_left g, hD, z3]
      push_cast
      grind
    · obtain ⟨D, hD⟩ := exists_drawing a A 0 1 l k y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨D, ?_⟩
      rw [Nat.max_eq_right g, hD, y3]
      push_cast
      grind
  · obtain ⟨A, rfl⟩ : ∃ A, n = 3 * A + 2 := ⟨n / 3, by omega⟩
    have hA : (3 * A + 2) / 3 = A := by omega
    have tA : 2 * (tri A : Int) + A = A * A := by exact_mod_cast tri_two A
    have mA : ((3 * A + 2 : Nat) : Int) = 3 * A + 2 := by push_cast; rfl
    rw [hA, mA, half_tri2 _ _ tA, ite_eq_right (by omega), ite_eq_right (by omega)]
    obtain ⟨z, z1, z2, z3⟩ := bonus_one k
    obtain ⟨y, y1, y2, y3⟩ := bonus_one l
    rcases Nat.le_total (bonus 1 l) (bonus 1 k) with g | g
    · obtain ⟨D, hD⟩ := exists_drawing a A 1 1 k l z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨D, ?_⟩
      rw [Nat.max_eq_left g, hD, z3]
      push_cast
      grind
    · obtain ⟨D, hD⟩ := exists_drawing a A 1 1 l k y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨D, ?_⟩
      rw [Nat.max_eq_right g, hD, y3]
      push_cast
      grind
/-- the same for large `m` -/
theorem upper_ratio (m n k l : Nat) (hm : m % 3 = 1) (h : 3 * (k + l) + 10 ≤ m) (hmn : m ≤ n) :
    ∃ D : BookDrawing m n 3, (crossings D : Int) + w m n k l ≤ (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) :=
  upper_corners m n k l hm (by omega) (by omega) (by omega) hmn
end BookCrossing.Ratio
