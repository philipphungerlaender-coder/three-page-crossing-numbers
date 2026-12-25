import BookCrossing.Flag.Main
import BookCrossing.Flag.Upper
import BookCrossing.Limit
/-! # The 3-page crossing number of `K_{m,n}` for all `m` and `n` -/
namespace BookCrossing
open BookCrossing.Flag

/-- The 3-page crossing number `c` of `K_{m,n}` satisfies `0.0267 m² n² - m n (m + n) / 4 ≤ c ≤ m (m - 1) n (n - 1) / 36`. -/
theorem crossing_number_Kmn (m n c : Nat) (h : IsBookCrossingNumber m n 3 c) :
    267 * (m * m * (n * n)) ≤ 10000 * c + 2500 * (m * n * (m + n)) ∧ 36 * c ≤ m * (m - 1) * (n * (n - 1)) := by
  obtain ⟨⟨D, hD⟩, hmin⟩ := h
  constructor
  · rw [← hD]; exact lower_bound D
  · exact Nat.le_trans (Nat.mul_le_mul_left 36 (hmin (drawing m n))) (drawing_crossings m n)

/-- For large `m` and `n`, the quotient `c / (m² n²)` lies between `0.0267 - ε` and `1 / 36 = 0.02777…`. -/
theorem limit_Kmn (ε : Rat) (hε : 0 < ε) : ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → ∀ c : Nat, IsBookCrossingNumber m n 3 c →
    267 / 10000 - ε < (c : Rat) / ((m : Rat) * m * ((n : Rat) * n)) ∧ (c : Rat) / ((m : Rat) * m * ((n : Rat) * n)) ≤ 1 / 36 := by
  refine ⟨ε.den, fun m n hm hn c h => ?_⟩
  obtain ⟨h1, h2⟩ := crossing_number_Kmn m n c h
  have hd := ε.den_pos
  have m0 : (0 : Rat) < m := by exact_mod_cast Nat.lt_of_lt_of_le hd hm
  have n0 : (0 : Rat) < n := by exact_mod_cast Nat.lt_of_lt_of_le hd hn
  have m2 : (0 : Rat) < (m : Rat) * m := Rat.mul_pos m0 m0
  have n2 : (0 : Rat) < (n : Rat) * n := Rat.mul_pos n0 n0
  have hs : (0 : Rat) < (m : Rat) * m * ((n : Rat) * n) := Rat.mul_pos m2 n2
  have key : ∀ k : Nat, ε.den ≤ k → 1 ≤ ε * k := by
    intro k hk
    have p : (ε.den : Rat) ≤ k := by exact_mod_cast hk
    exact Rat.le_trans (one_le_mul_den ε hε) (Rat.mul_le_mul_of_nonneg_left p (Rat.le_of_lt hε))
  have h1' : (267 : Rat) * ((m : Rat) * m * ((n : Rat) * n)) ≤ 10000 * c + 2500 * ((m : Rat) * n * (m + n)) := by exact_mod_cast h1
  have h2' : 36 * c ≤ m * m * (n * n) := Nat.le_trans h2 (Nat.mul_le_mul (Nat.mul_le_mul_left m (Nat.sub_le m 1)) (Nat.mul_le_mul_left n (Nat.sub_le n 1)))
  have h3 : (36 : Rat) * c ≤ (m : Rat) * m * ((n : Rat) * n) := by exact_mod_cast h2'
  constructor
  · rw [Rat.lt_div_iff hs]
    have e1 := Rat.mul_le_mul_of_nonneg_right (key m hm) (Rat.le_of_lt (Rat.mul_pos m0 n2))
    have e2 := Rat.mul_le_mul_of_nonneg_right (key n hn) (Rat.le_of_lt (Rat.mul_pos n0 m2))
    have e3 := Rat.mul_pos hε hs
    generalize (c : Rat) = w at *
    generalize (m : Rat) = a at *
    generalize (n : Rat) = b at *
    grind
  · apply Rat.not_lt.1
    intro h4
    rw [Rat.lt_div_iff hs] at h4
    generalize (m : Rat) * m * ((n : Rat) * n) = u at *
    generalize (c : Rat) = w at *
    grind

theorem exists_crossing_number (m n : Nat) : ∃ c, IsBookCrossingNumber m n 3 c := exists_crossingNumber (drawing m n)
end BookCrossing
