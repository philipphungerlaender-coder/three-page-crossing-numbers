import BookCrossing.Large
/-! # The error of the general construction for all `m ≤ n`: it is at most a constant times `n ^ 2 / m` -/
namespace BookCrossing
namespace Error

theorem two_bonus (e k : Nat) : 2 * Ratio.bonus e k ≤ k * k := by
  unfold Ratio.bonus
  have h1 : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
  have h2 : (k - 1) * (k - 1) ≤ k * k := Nat.mul_le_mul (Nat.sub_le k 1) (Nat.sub_le k 1)
  split <;> omega
theorem two_max (e e' k l : Nat) : 2 * ((max (Ratio.bonus e k) (Ratio.bonus e' l) : Nat) : Int) ≤ (k : Int) * k + (l : Int) * l := by
  have h1 := two_bonus e k
  have h2 := two_bonus e' l
  have h3 : 2 * max (Ratio.bonus e k) (Ratio.bonus e' l) ≤ k * k + l * l := by omega
  exact_mod_cast h3

/-- the savings are at most a constant times `n ^ 2 / m` -/
theorem saving_le (m n k l : Nat) (h : m % 3 = 1) (hm : 4 ≤ m) (hmn : m ≤ n) : (m : Int) * Ratio.w m n k l ≤ 2 * ((n : Int) * n) := by
  have key : ∃ a b : Int, 1 ≤ a ∧ a ≤ b ∧ (m : Int) ≤ 4 * a ∧ 3 * b ≤ n ∧ 2 * Ratio.w m n k l ≤ 2 * ((k + l) * (a + b)) - 2 * ((k * k + l * l) * a) + (k * k + l * l) := by
    refine ⟨((m / 3 : Nat) : Int), ((n / 3 : Nat) : Int), by omega, by omega, by omega, by omega, ?_⟩
    have ha : (0 : Int) ≤ ((m / 3 : Nat) : Int) := Int.natCast_nonneg _
    have hk : (0 : Int) ≤ (k : Int) * ((m / 3 : Nat) : Int) := Int.mul_nonneg (Int.natCast_nonneg _) ha
    have hl : (0 : Int) ≤ (l : Int) * ((m / 3 : Nat) : Int) := Int.mul_nonneg (Int.natCast_nonneg _) ha
    have hkl : (0 : Int) ≤ (k : Int) * (l : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have b0 := two_max 0 0 k l
    have b1 := two_max 1 0 k l
    have b2 := two_max 1 1 k l
    unfold Ratio.w
    simp only []
    split
    · grind
    · split <;> grind
  obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := key
  have s1 : 0 ≤ (a * k - (a + b)) * (a * k - (a + b)) := mul_self_nonneg _
  have s2 : 0 ≤ (a * l - (a + b)) * (a * l - (a + b)) := mul_self_nonneg _
  have q : (0 : Int) ≤ (k : Int) * k + (l : Int) * l := Int.add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  -- `a * saving ≤ (a + b) ^ 2`
  have h6 : a * (2 * Ratio.w m n k l) ≤ a * (2 * ((k + l) * (a + b)) - (k * k + l * l) * a) := by
    refine Int.mul_le_mul_of_nonneg_left ?_ (by omega)
    have : 0 ≤ (a - 1) * ((k : Int) * k + (l : Int) * l) := Int.mul_nonneg (by omega) q
    grind
  have h7 : a * Ratio.w m n k l ≤ (a + b) * (a + b) := by grind
  have h8 : (a + b) * (a + b) ≤ 4 * (b * b) := by
    have : 0 ≤ (b - a) * (3 * b + a) := Int.mul_nonneg (by omega) (by omega)
    grind
  have h9 : 9 * (b * b) ≤ (n : Int) * n := by
    have : 0 ≤ ((n : Int) - 3 * b) * (n + 3 * b) := Int.mul_nonneg (by omega) (by omega)
    grind
  rcases Int.le_total (Ratio.w m n k l) 0 with h0 | h0
  · have h10 : (m : Int) * Ratio.w m n k l ≤ (m : Int) * 0 := Int.mul_le_mul_of_nonneg_left h0 (Int.natCast_nonneg _)
    have h11 : (0 : Int) ≤ (n : Int) * n := mul_self_nonneg _
    omega
  · have h10 : (m : Int) * Ratio.w m n k l ≤ 4 * a * Ratio.w m n k l := Int.mul_le_mul_of_nonneg_right h3 h0
    have h11 : 4 * a * Ratio.w m n k l = 4 * (a * Ratio.w m n k l) := Int.mul_assoc _ _ _
    have h12 : (0 : Int) ≤ (n : Int) * n := mul_self_nonneg _
    omega

theorem maxUpTo_mem (F : Nat → Int) : ∀ r, ∃ i, Ratio.top F r = F i
  | 0 => ⟨0, rfl⟩
  | r + 1 => by
    show ∃ i, max (Ratio.top F r) (F (r + 1)) = F i
    obtain ⟨i, h⟩ := maxUpTo_mem F r
    rcases Int.le_total (Ratio.top F r) (F (r + 1)) with h1 | h1
    · exact ⟨r + 1, Int.max_eq_right h1⟩
    · exact ⟨i, by rw [Int.max_eq_left h1, h]⟩

theorem gain_le (m n : Nat) (hm : 4 ≤ m) (hmn : m ≤ n) : m * Ratio.gain m n ≤ 2 * (n * n) := by
  unfold Ratio.gain
  split
  · rename_i h
    obtain ⟨k, h1⟩ := maxUpTo_mem (fun k => Ratio.top (fun l => Ratio.w m n k l) (m / 3)) (m / 3)
    obtain ⟨l, h2⟩ := maxUpTo_mem (fun l => Ratio.w m n k l) (m / 3)
    rw [h1, h2]
    have h3 := saving_le m n k l h hm hmn
    rcases Int.le_total (Ratio.w m n k l) 0 with h0 | h0
    · rw [Int.toNat_of_nonpos h0]; omega
    · have h4 : ((m * (Ratio.w m n k l).toNat : Nat) : Int) = (m : Int) * Ratio.w m n k l := by rw [Int.natCast_mul, Int.toNat_of_nonneg h0]
      have h5 : ((m * (Ratio.w m n k l).toNat : Nat) : Int) ≤ ((2 * (n * n) : Nat) : Int) := by rw [h4]; simpa using h3
      exact Int.ofNat_le.mp h5
  · split
    · have h1 : 2 * (m / 3) - 1 ≤ n := by omega
      have h2 : m * (2 * (m / 3) - 1) ≤ n * n := Nat.mul_le_mul hmn h1
      omega
    · omega
end Error

/-- There is a constant `C` such that for all `m ≤ n` the 3-page crossing number of `K_{m,n}` is at least `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋ - C n ^ 2 / m`. -/
theorem crossing_number_Kmn_error : ∃ C : Nat, ∀ m n c : Nat, m ≤ n → IsBookCrossingNumber m n 3 c →
    m * ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6)) ≤ m * c + C * (n * n) := by
  obtain ⟨N1, K, h1⟩ := crossing_number_one_mod_three_wide 1 (Nat.le_refl 1)
  obtain ⟨N0, h2⟩ := Stable.exact_below 1 5
  obtain ⟨N2, hN2⟩ : ∃ N2, N2 = N0 + 5 * K := ⟨_, rfl⟩
  refine ⟨2 + (N1 + N2 + 4) * ((N1 + N2 + 4) * (N1 + N2 + 4)), fun m n c hmn hc => ?_⟩
  by_cases hm : N1 + N2 + 4 ≤ m
  · have hn : 2 * (n * n) ≤ (2 + (N1 + N2 + 4) * ((N1 + N2 + 4) * (N1 + N2 + 4))) * (n * n) := Nat.mul_le_mul_right _ (Nat.le_add_right 2 _)
    by_cases h : m % 3 ≠ 1 ∨ n ≤ K * m
    · have h' : m % 3 ≠ 1 ∨ (5 * n ≤ 1 * (m * m) ∧ ((n % 3 ≠ 2 ∧ 1 < 5 ∧ 72 * (1 * 5) < 16 * (5 * 5) + 9 * (1 * 1)) ∨ (n % 3 = 2 ∧ 9 * 1 < 4 * 5))) := by
        rcases h with h | h
        · exact Or.inl h
        · refine Or.inr ⟨?_, by omega⟩
          rw [Nat.one_mul]
          refine Nat.le_trans (Nat.mul_le_mul_left 5 h) ?_
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right m (by omega)
      have h3 := h2 m n c (by omega) hmn h' hc
      have h4 := Error.gain_le m n (by omega) hmn
      rw [← h3, Nat.mul_add]
      omega
    · have h5 : m % 3 = 1 := by omega
      have h6 : K * m ≤ n := by omega
      have h7 := (h1 m n c (by omega) h6 h5 hc).2
      have e1 : 6 * 1 * m * ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6)) = 6 * (m * ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6))) := by rw [Nat.mul_one, Nat.mul_assoc]
      have e2 : 6 * 1 * m * c = 6 * (m * c) := by rw [Nat.mul_one, Nat.mul_assoc]
      rw [e1, e2] at h7
      omega
  · have h3 : m ≤ N1 + N2 + 4 := by omega
    have h4 : (m - 1) * (m - 2) / 6 ≤ m * m := Nat.le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
    have h5 : (n - 1) * (n - 2) / 6 ≤ n * n := Nat.le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
    have h6 : m * ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6)) ≤ m * (m * m * (n * n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h4 h5)
    have h7 : m * (m * m) ≤ (N1 + N2 + 4) * ((N1 + N2 + 4) * (N1 + N2 + 4)) := Nat.mul_le_mul h3 (Nat.mul_le_mul h3 h3)
    have h8 : m * (m * m * (n * n)) = m * (m * m) * (n * n) := (Nat.mul_assoc _ _ _).symm
    have h9 : m * (m * m) * (n * n) ≤ (2 + (N1 + N2 + 4) * ((N1 + N2 + 4) * (N1 + N2 + 4))) * (n * n) := Nat.mul_le_mul_right _ (Nat.le_trans h7 (Nat.le_add_left _ 2))
    omega

end BookCrossing
