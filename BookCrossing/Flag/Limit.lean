import BookCrossing.Flag.Main
import BookCrossing.Flag.Upper
import BookCrossing.Limit
/-! # The 3-page crossing number of `K_{m,n}` for all `m` and `n` -/
namespace BookCrossing
open BookCrossing.Flag

/-- The 3-page crossing number `c` of `K_{m,n}` satisfies `0.0275 m² n² - m n (m + n) / 4 + m n / 4 ≤ c ≤ ⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋`. -/
theorem crossing_number_Kmn (m n c : Nat) (h : IsBookCrossingNumber m n 3 c) :
    11 * (m * m * (n * n)) + 100 * (m * n) ≤ 400 * c + 100 * (m * n * (m + n)) ∧ c ≤ (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨⟨D, hD⟩, hmin⟩ := h
  constructor
  · rw [← hD]; exact lower_bound D
  · exact Nat.le_trans (hmin (drawing m n)) (drawing_crossings m n)

/-- For `m, n ≥ 100` the lower bound has the same terms of lower order as the construction, which has about `(m² - 3 m) (n² - 3 n) / 36 = m² n² / 36 - m n (m + n) / 12 + m n / 4` crossings:
`0.0275 m² n² - m n (m + n) / 12 + m n / 4 ≤ c`. -/
theorem crossing_number_Kmn_large (m n c : Nat) (hm : 100 ≤ m) (hn : 100 ≤ n) (h : IsBookCrossingNumber m n 3 c) :
    33 * (m * m * (n * n)) + 300 * (m * n) ≤ 1200 * c + 100 * (m * n * (m + n)) := by
  obtain ⟨⟨D, hD⟩, -⟩ := h
  rw [← hD]; exact lower_bound_100 D hm hn

/-- For large `m` and `n`, the quotient `c / (m² n²)` lies between `0.0275 - ε` and `1 / 36 = 0.02777…`. -/
theorem limit_Kmn (ε : Rat) (hε : 0 < ε) : ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → ∀ c : Nat, IsBookCrossingNumber m n 3 c →
    11 / 400 - ε < (c : Rat) / ((m : Rat) * m * ((n : Rat) * n)) ∧ (c : Rat) / ((m : Rat) * m * ((n : Rat) * n)) ≤ 1 / 36 := by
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
  have h1' : (11 : Rat) * ((m : Rat) * m * ((n : Rat) * n)) ≤ 400 * c + 100 * ((m : Rat) * n * (m + n)) := by exact_mod_cast Nat.le_trans (Nat.le_add_right _ _) h1
  have six : ∀ k : Nat, 6 * ((k - 1) * (k - 2) / 6) ≤ k * k := fun k =>
    Nat.le_trans (Nat.mul_div_le _ 6) (Nat.mul_le_mul (Nat.sub_le k 1) (Nat.sub_le k 2))
  have h2' : 36 * c ≤ m * m * (n * n) := by
    have h4 := Nat.mul_le_mul (six m) (six n)
    have h5 : 6 * ((m - 1) * (m - 2) / 6) * (6 * ((n - 1) * (n - 2) / 6)) = 36 * ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6)) := by
      generalize (m - 1) * (m - 2) / 6 = x; generalize (n - 1) * (n - 2) / 6 = y; grind
    rw [h5] at h4
    exact Nat.le_trans (Nat.mul_le_mul_left 36 h2) h4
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
