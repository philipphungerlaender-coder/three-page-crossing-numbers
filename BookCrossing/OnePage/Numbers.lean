import BookCrossing.OnePage.Compare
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

/-- For `m, n ≥ 200` and 4, 5, 6, 7 and 8 pages the crossing number is at least `(p / q) m² n² - m n (m + n - k) / (4 k)`, with the same constants `p / q` as above. -/
theorem crossing_number_pages_large (m n k p q c : Nat)
    (hk : (k, p, q) ∈ [(4, 153, 10000), (5, 467, 50000), (6, 61, 10000), (7, 211, 50000), (8, 307, 100000)])
    (hm : 200 ≤ m) (hn : 200 ≤ n) (h : IsBookCrossingNumber m n k c) :
    4 * k * p * (m * m * (n * n)) + k * q * (m * n) ≤ q * (4 * k * c + m * n * (m + n)) := by
  obtain ⟨⟨D, hD⟩, _⟩ := h
  subst hD
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
  rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact OnePage.four_pages_large hm hn D
  · exact OnePage.five_pages_large hm hn D
  · exact OnePage.six_pages_large hm hn D
  · exact OnePage.seven_pages_large hm hn D
  · exact OnePage.eight_pages_large hm hn D

/-- The drawing of de Klerk, Pasechnik and Salazar divides both parts into `k` classes of almost equal size. It has at most `s t` crossings, where `s` and `t` are the numbers of pairs of vertices in the same class. For the part with `m` vertices we have `2 s = ⌊m / k⌋ (m + (m mod k) - k)`. If `k` divides `m` and `n`, then `s t = m n (m - k) (n - k) / (4 k²)`. -/
theorem crossing_number_pages_upper_classes (m n k c : Nat) (hk : 0 < k) (h : IsBookCrossingNumber m n k c) :
    4 * c ≤ m / k * (m + m % k - k) * (n / k * (n + n % k - k)) := by
  exact Nat.le_trans (Nat.mul_le_mul_left _ (h.2 (OnePage.classDrawing m n k hk))) (OnePage.upper_bound_classes m n k hk)

/-- For `m, n ≥ 200` and 4, 5, 6, 7 and 8 pages this number `s t` is at most `1.03`, `1.08`, `1.15`, `1.23` and `1.31` times the crossing number. -/
theorem crossing_number_pages_ratio (m n k r c : Nat) (hk : (k, r) ∈ [(4, 103), (5, 108), (6, 115), (7, 123), (8, 131)])
    (hm : 200 ≤ m) (hn : 200 ≤ n) (h : IsBookCrossingNumber m n k c) :
    100 * (m / k * (m + m % k - k) * (n / k * (n + n % k - k))) ≤ r * (4 * c) := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine OnePage.ratio_four hm hn ?_
    have h1 := crossing_number_pages_large m n 4 153 10000 c (by decide) hm hn h
    generalize m * m * (n * n) = A at *
    generalize m * n * (m + n) = B at *
    generalize m * n = E at *
    omega
  · refine OnePage.ratio_five hm hn ?_
    have h1 := crossing_number_pages_large m n 5 467 50000 c (by decide) hm hn h
    generalize m * m * (n * n) = A at *
    generalize m * n * (m + n) = B at *
    generalize m * n = E at *
    omega
  · refine OnePage.ratio_six hm hn ?_
    have h1 := crossing_number_pages_large m n 6 61 10000 c (by decide) hm hn h
    generalize m * m * (n * n) = A at *
    generalize m * n * (m + n) = B at *
    generalize m * n = E at *
    omega
  · refine OnePage.ratio_seven hm hn ?_
    have h1 := crossing_number_pages_large m n 7 211 50000 c (by decide) hm hn h
    generalize m * m * (n * n) = A at *
    generalize m * n * (m + n) = B at *
    generalize m * n = E at *
    omega
  · refine OnePage.ratio_eight hm hn ?_
    have h1 := crossing_number_pages_large m n 8 307 100000 c (by decide) hm hn h
    generalize m * m * (n * n) = A at *
    generalize m * n * (m + n) = B at *
    generalize m * n = E at *
    omega

/-- The crossing numbers in these statements exist. -/
theorem exists_crossing_number_pages (m n k : Nat) (hk : 0 < k) : ∃ c, IsBookCrossingNumber m n k c :=
  OnePage.exists_crossing_number m n k hk
end BookCrossing
