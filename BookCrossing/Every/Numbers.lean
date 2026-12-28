import BookCrossing.Every.Main
import BookCrossing.OnePage.Upper
/-! # Every number of pages: the statements for the paper -/
namespace BookCrossing

/-- For every number `k ≥ 2` of pages the crossing number is at least `(8 k + 3) / (48 k³) m² n² - m n max(m, n) / k`. -/
theorem crossing_number_pages_lower (m n k c : Nat) (hk : 2 ≤ k) (h : IsBookCrossingNumber m n k c) :
    (8 * k + 3) * (m * m * (n * n)) ≤ 48 * (k * k * k) * c + 48 * (k * k) * (m * n * max m n) := by
  obtain ⟨⟨D, hD⟩, _⟩ := h
  have h1 := Every.lower_bound hk D
  rw [hD] at h1; exact h1

/-- twice the number of pairs in the same class, compared with the square of the number of vertices -/
theorem Every.classes_lt {m : Nat} (hm : 0 < m) (k : Nat) : k * (m / k * (m + m % k - k)) < m * m := by
  have h1 := Nat.div_add_mod m k
  generalize m / k = q at *
  generalize m % k = r at *
  subst h1
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h; rw [Nat.zero_mul, Nat.mul_zero]; exact Nat.mul_pos hm hm
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    rw [show k * (p + 1) + r + r - k = k * p + 2 * r by rw [Nat.mul_succ]; omega]
    have e1 : (k * (p + 1) + r) * (k * (p + 1) + r) = k * ((p + 1) * (k * p + 2 * r)) + (k * (k * (p + 1)) + r * r) := by grind
    have h2 : 0 < k * (k * (p + 1)) + r * r := by
      rcases Nat.eq_zero_or_pos k with h3 | h3
      · subst h3
        rw [Nat.zero_mul, Nat.zero_add] at hm
        rw [Nat.zero_mul, Nat.zero_add]; exact Nat.mul_pos hm hm
      · exact Nat.add_pos_left (Nat.mul_pos h3 (Nat.mul_pos h3 (Nat.succ_pos p))) _
    omega
/-- The number of crossings of the drawing compared with a lower bound `m² n² ≤ a k² c`. -/
theorem Every.drawing_lt {m n k c a : Nat} (hm : 0 < m) (hn : 0 < n) (h : m * m * (n * n) ≤ a * (k * k * c)) :
    m / k * (m + m % k - k) * (n / k * (n + n % k - k)) < a * c := by
  have h1 := Nat.mul_lt_mul_of_lt_of_le (Every.classes_lt hm k) (Nat.le_of_lt (Every.classes_lt hn k)) (Nat.mul_pos hn hn)
  generalize m / k * (m + m % k - k) = s at *
  generalize n / k * (n + n % k - k) = t at *
  refine Nat.lt_of_mul_lt_mul_left (a := k * k) ?_
  have e1 : k * k * (s * t) = k * s * (k * t) := by grind
  have e2 : k * k * (a * c) = a * (k * k * c) := by grind
  rw [e1, e2]; exact Nat.lt_of_lt_of_le h1 h
/-- The error term if both parts have at least `x` vertices. -/
theorem Every.max_le {m n x : Nat} (hm : x ≤ m) (hn : x ≤ n) : x * (m * n * max m n) ≤ m * m * (n * n) := by
  rcases Nat.le_total m n with h | h
  · rw [Nat.max_eq_right h, show m * m * (n * n) = m * (m * n * n) by grind]; exact Nat.mul_le_mul_right _ hm
  · rw [Nat.max_eq_left h, show m * m * (n * n) = n * (m * n * m) by grind]; exact Nat.mul_le_mul_right _ hn

/-- For every number `k ≥ 2` of pages and all `m, n ≥ 24 k` this number `s t` is less than twice the crossing number. -/
theorem crossing_number_pages_double (m n k c : Nat) (hk : 2 ≤ k) (hm : 24 * k ≤ m) (hn : 24 * k ≤ n) (h : IsBookCrossingNumber m n k c) :
    m / k * (m + m % k - k) * (n / k * (n + n % k - k)) < 2 * (4 * c) := by
  have h1 := crossing_number_pages_lower m n k c hk h
  have h2 := Nat.mul_le_mul_left (2 * k) (Every.max_le hm hn)
  rw [show 2 * (4 * c) = 8 * c by omega]
  refine Every.drawing_lt (by omega) (by omega) (Nat.le_of_mul_le_mul_left (c := 6 * k) ?_ (by omega))
  rw [show 2 * k * (24 * k * (m * n * max m n)) = 48 * (k * k) * (m * n * max m n) by grind] at h2
  rw [show 6 * k * (8 * (k * k * c)) = 48 * (k * k * k) * c by grind]
  generalize m * m * (n * n) = x at *
  have e : (8 * k + 3) * x = 6 * k * x + 2 * k * x + 3 * x := by grind
  omega

/-- For every number `k ≥ 2` of pages and all `m, n ≥ 16 k²` it is less than `3 / 2` times the crossing number. -/
theorem crossing_number_pages_three_halves (m n k c : Nat) (hk : 2 ≤ k) (hm : 16 * (k * k) ≤ m) (hn : 16 * (k * k) ≤ n) (h : IsBookCrossingNumber m n k c) :
    2 * (m / k * (m + m % k - k) * (n / k * (n + n % k - k))) < 3 * (4 * c) := by
  have h0 : 0 < k * k := Nat.mul_pos (by omega) (by omega)
  have h1 := crossing_number_pages_lower m n k c hk h
  have h2 := Nat.mul_le_mul_left 3 (Every.max_le hm hn)
  have h3 : m / k * (m + m % k - k) * (n / k * (n + n % k - k)) < 6 * c := by
    refine Every.drawing_lt (by omega) (by omega) (Nat.le_of_mul_le_mul_left (c := 8 * k) ?_ (by omega))
    rw [show 3 * (16 * (k * k) * (m * n * max m n)) = 48 * (k * k) * (m * n * max m n) by grind] at h2
    rw [show 8 * k * (6 * (k * k * c)) = 48 * (k * k * k) * c by grind]
    generalize m * m * (n * n) = x at *
    rw [Nat.add_mul] at h1
    omega
  omega
end BookCrossing
