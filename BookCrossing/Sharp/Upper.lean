import BookCrossing.One.Main
/-!
# A better drawing if both `m` and `n` leave the remainder 1 modulo 3
-/
namespace BookCrossing.One
open BookCrossing BookCrossing.Check BookCrossing.Blocks

theorem case_both (d q : Nat) (hq : d ≤ 2 * q) : crossings ((plan d (mult (q + 1) (q + 1) 1 1 q)).drawing (q + 1 + (q + 1) + 1 + 1 + q)) + (2 * q - d) = c d * (3 * tri (q + 1) + (q + 1)) := by
  have h := crossings_mult d (q + 1) (q + 1) 1 1 q (by omega)
  have h1 := tri_two (q + 1)
  have e : V d (q + 1) (q + 1) 1 1 q + 4 * q = 2 * (c d * (3 * tri (q + 1) + (q + 1))) + c d * (q + 1 + (q + 1) + 1 + 1 + q) + 2 * d := by
    unfold V
    generalize tri (q + 1) = r at *
    unfold c
    generalize T d = t at *
    grind
  omega

/-- If `m ≥ 4` and `n ≥ 4` leave the remainder 1 modulo 3 and `n` is not much smaller than `m`, then the 3-page crossing number of `K_{m,n}` is at most
`⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋ - (2 ⌊n / 3⌋ - ⌊m / 3⌋ - 1)`. -/
theorem _root_.BookCrossing.crossing_number_both_one (m n c : Nat) (hm : m % 3 = 1) (hn : n % 3 = 1) (hm4 : 4 ≤ m) (hn4 : 4 ≤ n) (hq : m / 3 + 1 ≤ 2 * (n / 3)) (h : IsBookCrossingNumber m n 3 c) :
    c + (2 * (n / 3) - m / 3 - 1) ≤ (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = 3 * d + 4 := ⟨m / 3 - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 + (q + 1) + 1 + 1 + q := ⟨n / 3 - 1, by omega⟩
  have e6 : (3 * d + 4 - 1) * (3 * d + 4 - 2) / 6 = One.c d := by
    have h1 := c_eq d
    have e1 : 3 * d + 4 - 1 = 3 * (d + 1) := by omega
    have e2 : 3 * d + 4 - 2 = 3 * (d + 1) - 1 := by omega
    have : (3 * d + 4 - 1) * (3 * d + 4 - 2) = 6 * One.c d := by rw [e1, e2, Nat.mul_assoc, ← h1]; omega
    rw [this]; omega
  have h1 := h.2 ((plan d (mult (q + 1) (q + 1) 1 1 q)).drawing (q + 1 + (q + 1) + 1 + 1 + q))
  have h2 := case_both d q (by omega)
  have h4 := tri_two (q + 1)
  have e8 : (q + 1 + (q + 1) + 1 + 1 + q - 1) * (q + 1 + (q + 1) + 1 + 1 + q - 2) / 6 = 3 * tri (q + 1) + (q + 1) := by
    have e1 : q + 1 + (q + 1) + 1 + 1 + q - 1 = 3 * q + 3 := by omega
    have e2 : q + 1 + (q + 1) + 1 + 1 + q - 2 = 3 * q + 2 := by omega
    have : (3 * q + 3) * (3 * q + 2) = 6 * (3 * tri (q + 1) + (q + 1)) := by
      generalize tri (q + 1) = s at *; grind
    rw [e1, e2, this]; omega
  rw [e6, e8, ← h2]
  omega
end BookCrossing.One
