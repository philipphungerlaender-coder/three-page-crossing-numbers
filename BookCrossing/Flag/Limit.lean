import BookCrossing.Flag.Main
import BookCrossing.Flag.Upper
import BookCrossing.Limit
/-! # The 3-page crossing number of `K_{m,n}` for all `m` and `n` -/
namespace BookCrossing
open BookCrossing.Flag

/-- The lower bound as a polynomial: `(m² - 3 m) (n² - 3 n) / 36 - 5 (m + n)² / 12 ≤ c`. The construction has `(m² - 3 m) (n² - 3 n) / 36` crossings if `m` and `n` are divisible by 3. -/
theorem crossing_number_Kmn_lower (m n c : Nat) (h : IsBookCrossingNumber m n 3 c) :
    m * m * (n * n) + 9 * (m * n) ≤ 36 * c + 3 * (m * n * (m + n)) + 15 * ((m + n) * (m + n)) := by
  obtain ⟨⟨D, hD⟩, -⟩ := h
  rw [← hD]; exact lower_bound D

theorem six_le (m : Nat) : 6 * ((m - 1) * (m - 2) / 6) + 3 * m ≤ m * m + 2 := by
  have h := Nat.mul_div_le ((m - 1) * (m - 2)) 6
  match m with
  | 0 => decide
  | 1 => decide
  | k + 2 =>
    have e : (k + 2 - 1) * (k + 2 - 2) + 3 * (k + 2) = (k + 2) * (k + 2) + 2 := by
      show (k + 1) * k + 3 * (k + 2) = (k + 2) * (k + 2) + 2
      grind
    omega
/-- the construction has at most `(m + n)² / 2` crossings more than the lower bound -/
theorem gap_le {m n c : Nat} (h : m * m * (n * n) + 9 * (m * n) ≤ 36 * c + 3 * (m * n * (m + n)) + 15 * ((m + n) * (m + n))) :
    2 * ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6)) ≤ 2 * c + (m + n) * (m + n) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  have hp := six_le m
  have hq := six_le n
  generalize (m - 1) * (m - 2) / 6 = p at *
  generalize (n - 1) * (n - 2) / 6 = q at *
  have key : 2 * ((p : Int) * q) ≤ 2 * c + ((m : Int) + n) * (m + n) := by
    have h' : (m : Int) * m * (n * n) + 9 * (m * n) ≤ 36 * c + 3 * (m * n * (m + n)) + 15 * ((m + n) * (m + n)) := by exact_mod_cast h
    have hp' : 6 * (p : Int) ≤ m * m + 2 - 3 * m := by
      have : 6 * (p : Int) + 3 * m ≤ m * m + 2 := by exact_mod_cast hp
      omega
    have hq' : 6 * (q : Int) ≤ n * n + 2 - 3 * n := by
      have : 6 * (q : Int) + 3 * n ≤ n * n + 2 := by exact_mod_cast hq
      omega
    have h1 := Int.mul_le_mul hp' hq' (show (0 : Int) ≤ 6 * q by omega) (show (0 : Int) ≤ m * m + 2 - 3 * m by omega)
    have hm' : (1 : Int) ≤ m := by omega
    have hn' : (0 : Int) ≤ n := by omega
    generalize (c : Int) = w at *
    generalize (p : Int) = p' at *
    generalize (q : Int) = q' at *
    generalize (m : Int) = a at *
    generalize (n : Int) = b at *
    have hab : 0 ≤ a * b := Int.mul_nonneg (by omega) hn'
    have e1 : 6 * p' * (6 * q') = 36 * (p' * q') := by grind
    have e2 : (a * a + 2 - 3 * a) * (b * b + 2 - 3 * b) = a * a * (b * b) + 9 * (a * b) - 3 * (a * b * (a + b)) + 2 * (a * a) + 2 * (b * b) - 6 * a - 6 * b + 4 := by grind
    have e3 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by grind
    have ha2 : 0 ≤ a * a := Int.mul_nonneg (by omega) (by omega)
    have hb2 : 0 ≤ b * b := Int.mul_nonneg hn' hn'
    rw [e1, e2] at h1
    rw [e3] at h' ⊢
    omega
  exact_mod_cast key

/-- With `U = ⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋`, the 3-page crossing number `c` of `K_{m,n}` satisfies `U - (m + n)² / 2 ≤ c ≤ U`. -/
theorem crossing_number_Kmn (m n c : Nat) (h : IsBookCrossingNumber m n 3 c) :
    2 * ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6)) ≤ 2 * c + (m + n) * (m + n) ∧ c ≤ (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  refine ⟨gap_le (crossing_number_Kmn_lower m n c h), ?_⟩
  obtain ⟨-, hmin⟩ := h
  exact Nat.le_trans (hmin (drawing m n)) (drawing_crossings m n)
/-- For large `m` and `n`, the quotient `c / (m² n²)` lies between `1 / 36 - ε` and `1 / 36`: the limit is `1 / 36`. -/
theorem limit_Kmn (ε : Rat) (hε : 0 < ε) : ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → ∀ c : Nat, IsBookCrossingNumber m n 3 c →
    1 / 36 - ε < (c : Rat) / ((m : Rat) * m * ((n : Rat) * n)) ∧ (c : Rat) / ((m : Rat) * m * ((n : Rat) * n)) ≤ 1 / 36 := by
  refine ⟨2 * ε.den, fun m n hm hn c h => ?_⟩
  have h1 := crossing_number_Kmn_lower m n c h
  have h2 := (crossing_number_Kmn m n c h).2
  have hd : 0 < 2 * ε.den := Nat.mul_pos (by decide) ε.den_pos
  have m0 : (0 : Rat) < m := by exact_mod_cast Nat.lt_of_lt_of_le hd hm
  have n0 : (0 : Rat) < n := by exact_mod_cast Nat.lt_of_lt_of_le hd hn
  have m2 : (0 : Rat) < (m : Rat) * m := Rat.mul_pos m0 m0
  have n2 : (0 : Rat) < (n : Rat) * n := Rat.mul_pos n0 n0
  have hs : (0 : Rat) < (m : Rat) * m * ((n : Rat) * n) := Rat.mul_pos m2 n2
  have key : ∀ k : Nat, 2 * ε.den ≤ k → 2 ≤ ε * k := by
    intro k hk
    have p : (2 : Rat) * ε.den ≤ k := by exact_mod_cast hk
    have p1 := one_le_mul_den ε hε
    have p2 := Rat.mul_le_mul_of_nonneg_left p (Rat.le_of_lt hε)
    have p3 := Rat.mul_le_mul_of_nonneg_left p1 (show (0 : Rat) ≤ 2 by decide)
    grind
  have h1' : (m : Rat) * m * ((n : Rat) * n) ≤ 36 * c + 33 * ((m : Rat) * n * (m + n)) := by
    have hm1 : m ≤ m * n := Nat.le_mul_of_pos_right m (Nat.lt_of_lt_of_le hd hn)
    have hn1 : n ≤ m * n := Nat.le_mul_of_pos_left n (Nat.lt_of_lt_of_le hd hm)
    have h3 : (m + n) * (m + n) ≤ 2 * (m * n * (m + n)) := by
      have h4 := Nat.mul_le_mul_right (m + n) (show m + n ≤ 2 * (m * n) by omega)
      rwa [Nat.mul_assoc] at h4
    have h5 : m * m * (n * n) ≤ 36 * c + 33 * (m * n * (m + n)) := by omega
    exact_mod_cast h5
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
