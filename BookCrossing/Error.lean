import BookCrossing.Wide.Main
/-! # The error of the general construction for all `m ≤ n`: it is at most a constant times `n ^ 2 / m` -/
namespace BookCrossing

/-- There is a constant `C` such that for all `m ≤ n` the 3-page crossing number of `K_{m,n}` is at least `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋ - C n ^ 2 / m`. -/
theorem crossing_number_Kmn_error : ∃ C : Nat, ∀ m n c : Nat, m ≤ n → IsBookCrossingNumber m n 3 c →
    m * ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6)) ≤ m * c + C * (n * n) := by
  obtain ⟨C, h1⟩ := crossing_number_one_mod_three_all
  obtain ⟨M, h2⟩ := Stable.exact_rest
  refine ⟨1 + 2 * C + M * (M * M), fun m n c hmn hc => ?_⟩
  have q0 : ∀ x, x ≤ 1 + 2 * C + M * (M * M) → x * (n * n) ≤ (1 + 2 * C + M * (M * M)) * (n * n) := fun x h => Nat.mul_le_mul_right _ h
  by_cases e : m % 3 = 1
  · -- divide by `6 m`
    have h := (h1 m n c e hmn hc).1
    have k1 : m * m * n ≤ m * (n * n) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left m (Nat.mul_le_mul_right n hmn)
    have k2 : n * n ≤ m * (n * n) := Nat.le_mul_of_pos_left _ (by omega)
    have k3 := Nat.mul_le_mul_left C (Nat.add_le_add k1 k2)
    have k4 := Nat.mul_le_mul_left m (q0 (1 + 2 * C) (by omega))
    refine Nat.le_of_mul_le_mul_left (c := 6 * m) ?_ (by omega)
    generalize (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) = u at *
    generalize (1 + 2 * C + M * (M * M)) * (n * n) = z at *
    generalize n * n = y at *
    grind
  · by_cases hm : M ≤ m
    · have h := h2 m n c hm hmn e hc
      have r : gain m n ≤ n := by rw [Stable.gain_rest e]; split <;> omega
      have k := Nat.mul_le_mul hmn r
      have q := q0 1 (by omega)
      rw [← h, Nat.mul_add]; omega
    · have k1 : ∀ x : Nat, (x - 1) * (x - 2) / 6 ≤ x * x := fun x => Nat.le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
      have k2 := Nat.mul_le_mul_left m (Nat.mul_le_mul (k1 m) (k1 n))
      have k3 := Nat.mul_le_mul_right (n * n) (Nat.mul_le_mul (by omega : m ≤ M) (Nat.mul_le_mul (by omega : m ≤ M) (by omega : m ≤ M)))
      have q := q0 (M * (M * M)) (by omega)
      rw [Nat.mul_assoc m (m * m)] at k3
      omega
end BookCrossing
