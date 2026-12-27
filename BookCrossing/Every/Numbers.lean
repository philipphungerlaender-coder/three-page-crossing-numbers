import BookCrossing.Every.Main
import BookCrossing.OnePage.Upper
/-! # Every number of pages: the statements for the paper -/
namespace BookCrossing

/-- For every number `k ≥ 2` of pages the crossing number is at least `(8 k + 3) / (48 k³) m² n² - m n (m + n - 1) / 4`. -/
theorem crossing_number_pages_lower (m n k c : Nat) (hk : 2 ≤ k) (h : IsBookCrossingNumber m n k c) :
    (8 * k + 3) * (m * m * (n * n)) + 12 * (k * k * k) * (m * n) ≤ 12 * (k * k * k) * (4 * c + m * n * (m + n)) := by
  obtain ⟨⟨D, hD⟩, _⟩ := h
  have h1 := Every.lower_bound hk D
  rw [hD] at h1
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  · obtain ⟨s, hs⟩ : ∃ s, m + n = s + 1 := ⟨m + n - 1, by omega⟩
    rw [hs, Nat.add_sub_cancel] at h1
    rw [hs, show m * m * (n * n) = m * n * (m * n) by grind, show 12 * (k * k * k) * (4 * c + m * n * (s + 1)) = 12 * (k * k * k) * (4 * c + m * n * s) + 12 * (k * k * k) * (m * n) by grind]
    omega

/-- twice the number of pairs in the same class, compared with the square of the number of vertices -/
theorem Every.classes_le (m k : Nat) : k * (m / k * (m + m % k - k)) ≤ m * m := by
  have h1 := Nat.div_add_mod m k
  generalize m / k = q at *
  generalize m % k = r at *
  subst h1
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h; simp
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    rw [show k * (p + 1) + r + r - k = k * p + 2 * r by rw [Nat.mul_succ]; omega]
    have : (k * (p + 1) + r) * (k * (p + 1) + r) = k * ((p + 1) * (k * p + 2 * r)) + (k * (k * (p + 1)) + r * r) := by grind
    omega

/-- For every number `k ≥ 2` of pages and all `m, n ≥ 8 k³` this number `s t` is less than `3 / 2` times the crossing number. -/
theorem crossing_number_pages_three_halves (m n k c : Nat) (hk : 2 ≤ k) (hm : 8 * (k * k * k) ≤ m) (hn : 8 * (k * k * k) ≤ n) (h : IsBookCrossingNumber m n k c) :
    2 * (m / k * (m + m % k - k) * (n / k * (n + n % k - k))) < 3 * (4 * c) := by
  have h1 := crossing_number_pages_lower m n k c hk h
  have h2 := Nat.mul_le_mul (Every.classes_le m k) (Every.classes_le n k)
  generalize m / k * (m + m % k - k) = s at *
  generalize n / k * (n + n % k - k) = t at *
  have hk3 : 0 < k * k * k := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have h3 := Nat.mul_le_mul_right (m * n * n) hm
  have h4 := Nat.mul_le_mul_right (m * n * m) hn
  have h5 : 0 < m * n := Nat.mul_pos (by omega) (by omega)
  have h6 : 0 < k * k * k * (m * n) := Nat.mul_pos hk3 h5
  have e1 : 8 * (k * k * k) * (m * n * n) = 8 * (k * k * k * (m * n * n)) := by grind
  have e2 : 8 * (k * k * k) * (m * n * m) = 8 * (k * k * k * (m * n * m)) := by grind
  have e3 : m * (m * n * n) = m * m * (n * n) := by grind
  have e4 : n * (m * n * m) = m * m * (n * n) := by grind
  have e5 : 12 * (k * k * k) * (4 * c + m * n * (m + n)) = 48 * (k * k * k * c) + 12 * (k * k * k * (m * n * n)) + 12 * (k * k * k * (m * n * m)) := by grind
  have e6 : (8 * k + 3) * (m * m * (n * n)) = 8 * (k * (m * m * (n * n))) + 3 * (m * m * (n * n)) := by grind
  have e7 : 12 * (k * k * k) * (m * n) = 12 * (k * k * k * (m * n)) := by grind
  rw [e1, e3] at h3
  rw [e2, e4] at h4
  rw [e5, e6, e7] at h1
  have h7 : 8 * (k * (m * m * (n * n))) < 48 * (k * k * k * c) := by omega
  have h8 : 8 * (k * (k * s * (k * t))) ≤ 8 * (k * (m * m * (n * n))) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left k h2)
  refine Nat.lt_of_mul_lt_mul_left (a := 4 * (k * k * k)) ?_
  have e8 : 4 * (k * k * k) * (2 * (s * t)) = 8 * (k * (k * s * (k * t))) := by grind
  have e9 : 4 * (k * k * k) * (3 * (4 * c)) = 48 * (k * k * k * c) := by grind
  rw [e8, e9]
  omega
end BookCrossing
