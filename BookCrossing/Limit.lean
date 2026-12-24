import BookCrossing.Defs
/-! Existence of the crossing number, and the passage from explicit bounds to the limit. -/
namespace BookCrossing

/-- If there is a drawing at all, some drawing is best possible. -/
theorem exists_crossingNumber {m n k : Nat} (D : BookDrawing m n k) : ∃ c, IsBookCrossingNumber m n k c := by
  have key : ∀ c, ∀ D : BookDrawing m n k, crossings D = c → ∃ c, IsBookCrossingNumber m n k c := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ih =>
      intro D hD
      by_cases h : ∃ D' : BookDrawing m n k, crossings D' < c
      · obtain ⟨D', hD'⟩ := h
        exact ih _ hD' D' rfl
      · exact ⟨c, ⟨D, hD⟩, fun D' => Nat.le_of_not_lt fun hlt => h ⟨D', hlt⟩⟩
  exact key _ D rfl

theorem one_le_mul_den (ε : Rat) (hε : 0 < ε) : 1 ≤ ε * ε.den := by
  have hd : 0 < ε.den := ε.den_pos
  have hnum : 0 < ε.num := by
    have := (Rat.lt_iff 0 ε).mp hε
    simpa using this
  have hd' : (ε.den : Rat) ≠ 0 := by
    intro h; rw [Rat.natCast_eq_zero_iff] at h; omega
  have e0 : ε = (ε.num : Rat) / (ε.den : Rat) := by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  have e' : ε * ε.den = ε.num := by
    calc ε * ε.den = (ε.num : Rat) / (ε.den : Rat) * ε.den := congrArg (· * (ε.den : Rat)) e0
      _ = ε.num := Rat.div_mul_cancel hd'
  rw [e']
  exact_mod_cast hnum

/-- `a n² ≤ b c + d n` gives `c / n² > a / b - ε` for large `n`. -/
theorem lower_arith (a b d : Nat) (hb : 0 < b) (ε : Rat) (hε : 0 < ε) (n c : Nat) (hn : (d + 1) * ε.den ≤ n) (h : a * (n * n) ≤ b * c + d * n) :
    (a : Rat) / b - ε < (c : Rat) / ((n : Rat) * n) := by
  have n0 : 0 < n := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos d) ε.den_pos) hn
  have hn0 : (0 : Rat) < n := by exact_mod_cast n0
  have hb0 : (0 : Rat) < b := by exact_mod_cast hb
  have hb1 : (1 : Rat) ≤ b := by exact_mod_cast hb
  have hs : (0 : Rat) < (n : Rat) * n := Rat.mul_pos hn0 hn0
  have h' : (a : Rat) * ((n : Rat) * n) ≤ b * c + d * n := by exact_mod_cast h
  have hn' : ((d : Rat) + 1) * (ε.den : Rat) ≤ n := by exact_mod_cast hn
  have e1 := one_le_mul_den ε hε
  have d0 : (0 : Rat) ≤ (d : Rat) + 1 := by have : (0 : Rat) ≤ d := by exact_mod_cast Nat.zero_le d
                                            grind
  have e2 : (d : Rat) + 1 ≤ ε * n := by
    have p := Rat.mul_le_mul_of_nonneg_left hn' (Rat.le_of_lt hε)
    have q := Rat.mul_le_mul_of_nonneg_left e1 d0
    grind
  have e3 : ((d : Rat) + 1) * n ≤ ε * n * n := Rat.mul_le_mul_of_nonneg_right e2 (Rat.le_of_lt hn0)
  have e4 : ε * n * n ≤ b * (ε * n * n) := by
    have p : (0 : Rat) ≤ ε * n * n := Rat.le_trans (Rat.mul_nonneg d0 (Rat.le_of_lt hn0)) e3
    have := Rat.mul_le_mul_of_nonneg_right hb1 p
    grind
  have hr : (a : Rat) / b * b = a := Rat.div_mul_cancel (by intro h0; rw [h0] at hb0; exact Rat.lt_irrefl hb0)
  rw [Rat.lt_div_iff hs]
  generalize (a : Rat) / b = r at *
  apply Rat.lt_of_mul_lt_mul_left (c := (b : Rat)) _ (Rat.le_of_lt hb0)
  have e5 : (b : Rat) * ((r - ε) * ((n : Rat) * n)) = r * b * ((n : Rat) * n) - b * (ε * n * n) := by grind
  rw [e5, hr]; grind

/-- `b c ≤ a (n + e)²` gives `c / n² < a / b + ε` for large `n`. -/
theorem upper_arith (a b e : Nat) (hb : 0 < b) (ε : Rat) (hε : 0 < ε) (n c : Nat) (hn : (a * (2 * e + e * e) + 1) * ε.den ≤ n) (h : b * c ≤ a * ((n + e) * (n + e))) :
    (c : Rat) / ((n : Rat) * n) < (a : Rat) / b + ε := by
  have n0 : 0 < n := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) ε.den_pos) hn
  have hn0 : (0 : Rat) < n := by exact_mod_cast n0
  have hb0 : (0 : Rat) < b := by exact_mod_cast hb
  have hb1 : (1 : Rat) ≤ b := by exact_mod_cast hb
  have hs : (0 : Rat) < (n : Rat) * n := Rat.mul_pos hn0 hn0
  have hN : b * c ≤ a * (n * n) + a * (2 * e + e * e) * n := by
    have h1 : (n + e) * (n + e) = n * n + (2 * e * n + e * e) := by grind
    have h2 : 2 * e * n + e * e ≤ (2 * e + e * e) * n := by
      have : e * e * 1 ≤ e * e * n := Nat.mul_le_mul_left _ n0
      rw [Nat.add_mul]; omega
    have h3 : a * (2 * e * n + e * e) ≤ a * ((2 * e + e * e) * n) := Nat.mul_le_mul_left _ h2
    rw [h1, Nat.mul_add] at h
    have h4 : a * ((2 * e + e * e) * n) = a * (2 * e + e * e) * n := (Nat.mul_assoc _ _ _).symm
    omega
  generalize a * (2 * e + e * e) = d at *
  have h' : (b : Rat) * c ≤ a * ((n : Rat) * n) + d * n := by exact_mod_cast hN
  have hn' : ((d : Rat) + 1) * (ε.den : Rat) ≤ n := by exact_mod_cast hn
  have e1 := one_le_mul_den ε hε
  have d0 : (0 : Rat) ≤ (d : Rat) + 1 := by have : (0 : Rat) ≤ d := by exact_mod_cast Nat.zero_le d
                                            grind
  have e2 : (d : Rat) + 1 ≤ ε * n := by
    have p := Rat.mul_le_mul_of_nonneg_left hn' (Rat.le_of_lt hε)
    have q := Rat.mul_le_mul_of_nonneg_left e1 d0
    grind
  have e3 : ((d : Rat) + 1) * n ≤ ε * n * n := Rat.mul_le_mul_of_nonneg_right e2 (Rat.le_of_lt hn0)
  have e4 : ε * n * n ≤ b * (ε * n * n) := by
    have p : (0 : Rat) ≤ ε * n * n := Rat.le_trans (Rat.mul_nonneg d0 (Rat.le_of_lt hn0)) e3
    have := Rat.mul_le_mul_of_nonneg_right hb1 p
    grind
  have hr : (a : Rat) / b * b = a := Rat.div_mul_cancel (by intro h0; rw [h0] at hb0; exact Rat.lt_irrefl hb0)
  rw [Rat.div_lt_iff hs]
  generalize (a : Rat) / b = r at *
  apply Rat.lt_of_mul_lt_mul_left (c := (b : Rat)) _ (Rat.le_of_lt hb0)
  have e5 : (b : Rat) * ((r + ε) * ((n : Rat) * n)) = r * b * ((n : Rat) * n) + b * (ε * n * n) := by grind
  rw [e5, hr]; grind
end BookCrossing
