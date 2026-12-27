import BookCrossing.OnePage.Upper
import BookCrossing.OnePage.Pages4
import BookCrossing.OnePage.Pages5
import BookCrossing.OnePage.Pages6
import BookCrossing.OnePage.Pages7
import BookCrossing.OnePage.Pages8
/-! # Crossing numbers of `K_{m,n}` on four and more pages: the statements for the paper -/
namespace BookCrossing

/-- For every number `k` of pages the crossing number is at most `(1 / k²) (m choose 2) (n choose 2)` (de Klerk, Pasechnik and Salazar). -/
theorem crossing_number_pages_upper (m n k c : Nat) (hk : 0 < k) (h : IsBookCrossingNumber m n k c) : 4 * (k * k) * c ≤ m * (m - 1) * (n * (n - 1)) := by
  exact Nat.le_trans (Nat.mul_le_mul_left _ (h.2 (OnePage.classDrawing m n k hk))) (OnePage.upper_bound m n k hk)

/-- The 4-page crossing number `c` of `K_{m,n}` satisfies `0.0153 m² n² - m n (m + n) / 4 + m n / 4 ≤ c ≤ m (m - 1) n (n - 1) / 64`. -/
theorem crossing_number_four_pages (m n c : Nat) (h : IsBookCrossingNumber m n 4 c) :
    153 * (m * m * (n * n)) + 2500 * (m * n) ≤ 10000 * c + 2500 * (m * n * (m + n)) ∧ 64 * c ≤ m * (m - 1) * (n * (n - 1)) := by
  obtain ⟨⟨D, hD⟩, hc⟩ := h
  have h1 := OnePage.four_pages D
  have h2 := OnePage.upper_bound m n 4 (by decide)
  have h3 := Nat.mul_le_mul_left (4 * (4 * 4)) (hc (OnePage.classDrawing m n 4 (by decide)))
  rw [hD] at h1
  generalize m * (m - 1) * (n * (n - 1)) = U at *
  generalize m * m * (n * n) = A at *
  generalize m * n * (m + n) = B at *
  generalize m * n = E at *
  constructor <;> omega

/-- The 5-page crossing number `c` of `K_{m,n}` satisfies `0.00934 m² n² - m n (m + n) / 4 + m n / 4 ≤ c ≤ m (m - 1) n (n - 1) / 100`. -/
theorem crossing_number_five_pages (m n c : Nat) (h : IsBookCrossingNumber m n 5 c) :
    467 * (m * m * (n * n)) + 12500 * (m * n) ≤ 50000 * c + 12500 * (m * n * (m + n)) ∧ 100 * c ≤ m * (m - 1) * (n * (n - 1)) := by
  obtain ⟨⟨D, hD⟩, hc⟩ := h
  have h1 := OnePage.five_pages D
  have h2 := OnePage.upper_bound m n 5 (by decide)
  have h3 := Nat.mul_le_mul_left (4 * (5 * 5)) (hc (OnePage.classDrawing m n 5 (by decide)))
  rw [hD] at h1
  generalize m * (m - 1) * (n * (n - 1)) = U at *
  generalize m * m * (n * n) = A at *
  generalize m * n * (m + n) = B at *
  generalize m * n = E at *
  constructor <;> omega

/-- The 6-page crossing number `c` of `K_{m,n}` satisfies `0.0061 m² n² - m n (m + n) / 4 + m n / 4 ≤ c ≤ m (m - 1) n (n - 1) / 144`. -/
theorem crossing_number_six_pages (m n c : Nat) (h : IsBookCrossingNumber m n 6 c) :
    61 * (m * m * (n * n)) + 2500 * (m * n) ≤ 10000 * c + 2500 * (m * n * (m + n)) ∧ 144 * c ≤ m * (m - 1) * (n * (n - 1)) := by
  obtain ⟨⟨D, hD⟩, hc⟩ := h
  have h1 := OnePage.six_pages D
  have h2 := OnePage.upper_bound m n 6 (by decide)
  have h3 := Nat.mul_le_mul_left (4 * (6 * 6)) (hc (OnePage.classDrawing m n 6 (by decide)))
  rw [hD] at h1
  generalize m * (m - 1) * (n * (n - 1)) = U at *
  generalize m * m * (n * n) = A at *
  generalize m * n * (m + n) = B at *
  generalize m * n = E at *
  constructor <;> omega

/-- The 7-page crossing number `c` of `K_{m,n}` satisfies `0.00422 m² n² - m n (m + n) / 4 + m n / 4 ≤ c ≤ m (m - 1) n (n - 1) / 196`. -/
theorem crossing_number_seven_pages (m n c : Nat) (h : IsBookCrossingNumber m n 7 c) :
    211 * (m * m * (n * n)) + 12500 * (m * n) ≤ 50000 * c + 12500 * (m * n * (m + n)) ∧ 196 * c ≤ m * (m - 1) * (n * (n - 1)) := by
  obtain ⟨⟨D, hD⟩, hc⟩ := h
  have h1 := OnePage.seven_pages D
  have h2 := OnePage.upper_bound m n 7 (by decide)
  have h3 := Nat.mul_le_mul_left (4 * (7 * 7)) (hc (OnePage.classDrawing m n 7 (by decide)))
  rw [hD] at h1
  generalize m * (m - 1) * (n * (n - 1)) = U at *
  generalize m * m * (n * n) = A at *
  generalize m * n * (m + n) = B at *
  generalize m * n = E at *
  constructor <;> omega

/-- The 8-page crossing number `c` of `K_{m,n}` satisfies `0.00307 m² n² - m n (m + n) / 4 + m n / 4 ≤ c ≤ m (m - 1) n (n - 1) / 256`. -/
theorem crossing_number_eight_pages (m n c : Nat) (h : IsBookCrossingNumber m n 8 c) :
    307 * (m * m * (n * n)) + 25000 * (m * n) ≤ 100000 * c + 25000 * (m * n * (m + n)) ∧ 256 * c ≤ m * (m - 1) * (n * (n - 1)) := by
  obtain ⟨⟨D, hD⟩, hc⟩ := h
  have h1 := OnePage.eight_pages D
  have h2 := OnePage.upper_bound m n 8 (by decide)
  have h3 := Nat.mul_le_mul_left (4 * (8 * 8)) (hc (OnePage.classDrawing m n 8 (by decide)))
  rw [hD] at h1
  generalize m * (m - 1) * (n * (n - 1)) = U at *
  generalize m * m * (n * n) = A at *
  generalize m * n * (m + n) = B at *
  generalize m * n = E at *
  constructor <;> omega

/-- The crossing numbers in these statements exist. -/
theorem exists_crossing_number_pages (m n k : Nat) (hk : 0 < k) : ∃ c, IsBookCrossingNumber m n k c :=
  OnePage.exists_crossing_number m n k hk
end BookCrossing
