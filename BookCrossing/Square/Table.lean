import BookCrossing.Square.Far
/-!
# The formula `Ratio.wide` for the best sizes

`wide_target` is a lower bound for the number of crossings saved by the formula with the same number of special edges at both corners, and `wide_best` is its exact value in terms of the sizes of the groups.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

/-- the formula for groups with `b - β`, `b - β + j` and `b - β + j'` vertices -/
def form (a b : Nat) (j j' : Nat) (Q β : Int) (k l : Nat) : Int := (k + l) * (b - β) - (a - 1) * (k * ((k : Int) - j) + l * ((l : Int) - j')) - k * l + (max (kappa j k) (kappa j' l) : Nat) - Q * (a * a - a - 1)
theorem wide_00 {m n a b : Nat} (hm : m + 2 = 3 * a) (hn : n + 0 = 3 * b) (hb : 5 ≤ b) (k l : Nat) : wide m n 0 k l = form a b 0 0 0 0 k l := by
  obtain ⟨x, hx⟩ : ∃ x, b = x + 0 := ⟨b - 0, by omega⟩
  have T := tri_thirds (x + 0) 0 (by decide) (by omega)
  rw [show 3 * (x + 0) + 0 = n by omega] at T
  have t1 := tri_shift x 1
  have t2 := tri_shift x 2
  have t3 := tri_shift x 3
  have t4 := tri_shift x 4
  rw [show Blocks.tri 1 = 0 from rfl] at t1
  rw [show Blocks.tri 2 = 1 from rfl] at t2
  rw [show Blocks.tri 3 = 3 from rfl] at t3
  rw [show Blocks.tri 4 = 6 from rfl] at t4
  rw [wide_form (B := x) (j := 0) (j' := 0) (Q := 0) (by omega) (by omega) (by omega) (by rw [T]; simp only [Nat.add_zero] at *; omega)]
  have m3 : ((m / 3 : Nat) : Int) = a - 1 := by omega
  have ex : (x : Int) = b - 0 := by omega
  rw [m3, ex]
  unfold form
  generalize ((max (kappa 0 k) (kappa 0 l) : Nat) : Int) = M
  push_cast
  grind
theorem wide_01 {m n a b : Nat} (hm : m + 2 = 3 * a) (hn : n + 0 = 3 * b) (hb : 5 ≤ b) (k l : Nat) : wide m n 1 k l = form a b 2 1 1 1 k l := by
  obtain ⟨x, hx⟩ : ∃ x, b = x + 1 := ⟨b - 1, by omega⟩
  have T := tri_thirds (x + 1) 0 (by decide) (by omega)
  rw [show 3 * (x + 1) + 0 = n by omega] at T
  have t1 := tri_shift x 1
  have t2 := tri_shift x 2
  have t3 := tri_shift x 3
  have t4 := tri_shift x 4
  rw [show Blocks.tri 1 = 0 from rfl] at t1
  rw [show Blocks.tri 2 = 1 from rfl] at t2
  rw [show Blocks.tri 3 = 3 from rfl] at t3
  rw [show Blocks.tri 4 = 6 from rfl] at t4
  rw [wide_form (B := x) (j := 2) (j' := 1) (Q := 1) (by omega) (by omega) (by omega) (by rw [T]; simp only [Nat.add_zero] at *; omega)]
  have m3 : ((m / 3 : Nat) : Int) = a - 1 := by omega
  have ex : (x : Int) = b - 1 := by omega
  rw [m3, ex]
  unfold form
  generalize ((max (kappa 2 k) (kappa 1 l) : Nat) : Int) = M
  push_cast
  grind
theorem wide_02 {m n a b : Nat} (hm : m + 2 = 3 * a) (hn : n + 0 = 3 * b) (hb : 5 ≤ b) (k l : Nat) : wide m n 2 k l = form a b 3 3 3 2 k l := by
  obtain ⟨x, hx⟩ : ∃ x, b = x + 2 := ⟨b - 2, by omega⟩
  have T := tri_thirds (x + 2) 0 (by decide) (by omega)
  rw [show 3 * (x + 2) + 0 = n by omega] at T
  have t1 := tri_shift x 1
  have t2 := tri_shift x 2
  have t3 := tri_shift x 3
  have t4 := tri_shift x 4
  rw [show Blocks.tri 1 = 0 from rfl] at t1
  rw [show Blocks.tri 2 = 1 from rfl] at t2
  rw [show Blocks.tri 3 = 3 from rfl] at t3
  rw [show Blocks.tri 4 = 6 from rfl] at t4
  rw [wide_form (B := x) (j := 3) (j' := 3) (Q := 3) (by omega) (by omega) (by omega) (by rw [T]; simp only [Nat.add_zero] at *; omega)]
  have m3 : ((m / 3 : Nat) : Int) = a - 1 := by omega
  have ex : (x : Int) = b - 2 := by omega
  rw [m3, ex]
  unfold form
  generalize ((max (kappa 3 k) (kappa 3 l) : Nat) : Int) = M
  push_cast
  grind
theorem wide_10 {m n a b : Nat} (hm : m + 2 = 3 * a) (hn : n + 1 = 3 * b) (hb : 5 ≤ b) (k l : Nat) : wide m n 0 k l = form a b 1 1 0 1 k l := by
  obtain ⟨x, hx⟩ : ∃ x, b = x + 1 := ⟨b - 1, by omega⟩
  have T := tri_thirds (x + 0) 2 (by decide) (by omega)
  rw [show 3 * (x + 0) + 2 = n by omega] at T
  have t1 := tri_shift x 1
  have t2 := tri_shift x 2
  have t3 := tri_shift x 3
  have t4 := tri_shift x 4
  rw [show Blocks.tri 1 = 0 from rfl] at t1
  rw [show Blocks.tri 2 = 1 from rfl] at t2
  rw [show Blocks.tri 3 = 3 from rfl] at t3
  rw [show Blocks.tri 4 = 6 from rfl] at t4
  rw [wide_form (B := x) (j := 1) (j' := 1) (Q := 0) (by omega) (by omega) (by omega) (by rw [T]; simp only [Nat.add_zero] at *; omega)]
  have m3 : ((m / 3 : Nat) : Int) = a - 1 := by omega
  have ex : (x : Int) = b - 1 := by omega
  rw [m3, ex]
  unfold form
  generalize ((max (kappa 1 k) (kappa 1 l) : Nat) : Int) = M
  push_cast
  grind
theorem wide_11 {m n a b : Nat} (hm : m + 2 = 3 * a) (hn : n + 1 = 3 * b) (hb : 5 ≤ b) (k l : Nat) : wide m n 1 k l = form a b 3 2 2 2 k l := by
  obtain ⟨x, hx⟩ : ∃ x, b = x + 2 := ⟨b - 2, by omega⟩
  have T := tri_thirds (x + 1) 2 (by decide) (by omega)
  rw [show 3 * (x + 1) + 2 = n by omega] at T
  have t1 := tri_shift x 1
  have t2 := tri_shift x 2
  have t3 := tri_shift x 3
  have t4 := tri_shift x 4
  rw [show Blocks.tri 1 = 0 from rfl] at t1
  rw [show Blocks.tri 2 = 1 from rfl] at t2
  rw [show Blocks.tri 3 = 3 from rfl] at t3
  rw [show Blocks.tri 4 = 6 from rfl] at t4
  rw [wide_form (B := x) (j := 3) (j' := 2) (Q := 2) (by omega) (by omega) (by omega) (by rw [T]; simp only [Nat.add_zero] at *; omega)]
  have m3 : ((m / 3 : Nat) : Int) = a - 1 := by omega
  have ex : (x : Int) = b - 2 := by omega
  rw [m3, ex]
  unfold form
  generalize ((max (kappa 3 k) (kappa 2 l) : Nat) : Int) = M
  push_cast
  grind
theorem wide_12 {m n a b : Nat} (hm : m + 2 = 3 * a) (hn : n + 1 = 3 * b) (hb : 5 ≤ b) (k l : Nat) : wide m n 2 k l = form a b 4 4 5 3 k l := by
  obtain ⟨x, hx⟩ : ∃ x, b = x + 3 := ⟨b - 3, by omega⟩
  have T := tri_thirds (x + 2) 2 (by decide) (by omega)
  rw [show 3 * (x + 2) + 2 = n by omega] at T
  have t1 := tri_shift x 1
  have t2 := tri_shift x 2
  have t3 := tri_shift x 3
  have t4 := tri_shift x 4
  rw [show Blocks.tri 1 = 0 from rfl] at t1
  rw [show Blocks.tri 2 = 1 from rfl] at t2
  rw [show Blocks.tri 3 = 3 from rfl] at t3
  rw [show Blocks.tri 4 = 6 from rfl] at t4
  rw [wide_form (B := x) (j := 4) (j' := 4) (Q := 5) (by omega) (by omega) (by omega) (by rw [T]; simp only [Nat.add_zero] at *; omega)]
  have m3 : ((m / 3 : Nat) : Int) = a - 1 := by omega
  have ex : (x : Int) = b - 3 := by omega
  rw [m3, ex]
  unfold form
  generalize ((max (kappa 4 k) (kappa 4 l) : Nat) : Int) = M
  push_cast
  grind
theorem wide_20 {m n a b : Nat} (hm : m + 2 = 3 * a) (hn : n + 2 = 3 * b) (hb : 5 ≤ b) (k l : Nat) : wide m n 0 k l = form a b 1 0 0 1 k l := by
  obtain ⟨x, hx⟩ : ∃ x, b = x + 1 := ⟨b - 1, by omega⟩
  have T := tri_thirds (x + 0) 1 (by decide) (by omega)
  rw [show 3 * (x + 0) + 1 = n by omega] at T
  have t1 := tri_shift x 1
  have t2 := tri_shift x 2
  have t3 := tri_shift x 3
  have t4 := tri_shift x 4
  rw [show Blocks.tri 1 = 0 from rfl] at t1
  rw [show Blocks.tri 2 = 1 from rfl] at t2
  rw [show Blocks.tri 3 = 3 from rfl] at t3
  rw [show Blocks.tri 4 = 6 from rfl] at t4
  rw [wide_form (B := x) (j := 1) (j' := 0) (Q := 0) (by omega) (by omega) (by omega) (by rw [T]; simp only [Nat.add_zero] at *; omega)]
  have m3 : ((m / 3 : Nat) : Int) = a - 1 := by omega
  have ex : (x : Int) = b - 1 := by omega
  rw [m3, ex]
  unfold form
  generalize ((max (kappa 1 k) (kappa 0 l) : Nat) : Int) = M
  push_cast
  grind
theorem wide_21 {m n a b : Nat} (hm : m + 2 = 3 * a) (hn : n + 2 = 3 * b) (hb : 5 ≤ b) (k l : Nat) : wide m n 1 k l = form a b 2 2 1 2 k l := by
  obtain ⟨x, hx⟩ : ∃ x, b = x + 2 := ⟨b - 2, by omega⟩
  have T := tri_thirds (x + 1) 1 (by decide) (by omega)
  rw [show 3 * (x + 1) + 1 = n by omega] at T
  have t1 := tri_shift x 1
  have t2 := tri_shift x 2
  have t3 := tri_shift x 3
  have t4 := tri_shift x 4
  rw [show Blocks.tri 1 = 0 from rfl] at t1
  rw [show Blocks.tri 2 = 1 from rfl] at t2
  rw [show Blocks.tri 3 = 3 from rfl] at t3
  rw [show Blocks.tri 4 = 6 from rfl] at t4
  rw [wide_form (B := x) (j := 2) (j' := 2) (Q := 1) (by omega) (by omega) (by omega) (by rw [T]; simp only [Nat.add_zero] at *; omega)]
  have m3 : ((m / 3 : Nat) : Int) = a - 1 := by omega
  have ex : (x : Int) = b - 2 := by omega
  rw [m3, ex]
  unfold form
  generalize ((max (kappa 2 k) (kappa 2 l) : Nat) : Int) = M
  push_cast
  grind
theorem wide_22 {m n a b : Nat} (hm : m + 2 = 3 * a) (hn : n + 2 = 3 * b) (hb : 5 ≤ b) (k l : Nat) : wide m n 2 k l = form a b 4 3 4 3 k l := by
  obtain ⟨x, hx⟩ : ∃ x, b = x + 3 := ⟨b - 3, by omega⟩
  have T := tri_thirds (x + 2) 1 (by decide) (by omega)
  rw [show 3 * (x + 2) + 1 = n by omega] at T
  have t1 := tri_shift x 1
  have t2 := tri_shift x 2
  have t3 := tri_shift x 3
  have t4 := tri_shift x 4
  rw [show Blocks.tri 1 = 0 from rfl] at t1
  rw [show Blocks.tri 2 = 1 from rfl] at t2
  rw [show Blocks.tri 3 = 3 from rfl] at t3
  rw [show Blocks.tri 4 = 6 from rfl] at t4
  rw [wide_form (B := x) (j := 4) (j' := 3) (Q := 4) (by omega) (by omega) (by omega) (by rw [T]; simp only [Nat.add_zero] at *; omega)]
  have m3 : ((m / 3 : Nat) : Int) = a - 1 := by omega
  have ex : (x : Int) = b - 3 := by omega
  rw [m3, ex]
  unfold form
  generalize ((max (kappa 4 k) (kappa 3 l) : Nat) : Int) = M
  push_cast
  grind

/-- the number `kappa` for small differences -/
theorem kappa_low {j : Nat} (hj : j ≤ 4) (q : Nat) : (q : Int) * q - 8 * q - 4 ≤ 4 * (kappa j q : Nat) := by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · have h1 := bonus_zero q
    have h2 : kappa 0 q = bonus 0 q := rfl
    have h3 := mul_self_nonneg (q : Int)
    rw [h2]; omega
  · rw [kappa_pos h]
    by_cases g : j ≤ q
    · obtain ⟨x, rfl⟩ : ∃ x, q = j + x := ⟨q - j, by omega⟩
      rw [Nat.add_sub_cancel_left]
      have h1 : x * x ≤ 4 * (x * x / 4) + 3 := by omega
      have h2 : ((x * x : Nat) : Int) ≤ ((4 * (x * x / 4) + 3 : Nat) : Int) := Int.ofNat_le.2 h1
      push_cast at h2 ⊢
      have h3 := Int.mul_nonneg (by omega : (0 : Int) ≤ 4 - j) (by omega : (0 : Int) ≤ j + 2 * x)
      grind
    · have h1 := Int.mul_nonneg (by omega : (0 : Int) ≤ q) (by omega : (0 : Int) ≤ 8 - q)
      have h2 : (q : Int) * (8 - q) = 8 * q - q * q := by grind
      omega
/-- the formula for the same number of special edges at both corners -/
theorem form_low {a b j j' : Nat} {Q β : Int} (hj : j ≤ 4) (hβ : 0 ≤ β ∧ β ≤ 3) (hQ : 0 ≤ Q) (q : Nat) :
    8 * ((q : Int) * b) - 8 * ((a - 1) * ((q : Int) * q)) + 4 * (((j : Int) + j') * ((a - 1) * (q : Int))) - 3 * ((q : Int) * q) - 32 * q - 4 - 4 * (Q * ((a : Int) * a)) ≤ 4 * form a b j j' Q β q q := by
  have h1 := kappa_low hj q
  have h2 := Int.ofNat_le.2 (Nat.le_max_left (kappa j q) (kappa j' q))
  have h3 := Int.mul_nonneg (by omega : (0 : Int) ≤ q) (by omega : 0 ≤ 3 - β)
  have h4 := Int.mul_nonneg hQ (by omega : (0 : Int) ≤ a + 1)
  unfold form
  generalize ((max (kappa j q) (kappa j' q) : Nat) : Int) = M at *
  have e : 4 * (((q : Int) + q) * (b - β) - (a - 1) * (q * ((q : Int) - j) + q * ((q : Int) - j')) - q * q + M - Q * (a * a - a - 1)) =
      8 * ((q : Int) * b) - 8 * (q * β) - 8 * ((a - 1) * ((q : Int) * q)) + 4 * (((j : Int) + j') * ((a - 1) * (q : Int))) - 4 * ((q : Int) * q) + 4 * M - 4 * (Q * ((a : Int) * a)) + 4 * (Q * (a + 1)) := by grind
  have e2 : (q : Int) * (3 - β) = 3 * q - q * β := by grind
  rw [e]
  omega
/-- **The formula for the best sizes that belong to the numbers `G` and `Q`** -/
theorem wide_target {m n a b : Nat} {d G Q : Int} (hm : m + 2 = 3 * a) (hd : (n : Int) + d = 3 * b) (hb : 5 ≤ b) (h : Tgt d G Q) : ∃ i, i ≤ 2 ∧ (i = 0 → Q = 0) ∧ ∀ q : Nat,
    8 * ((q : Int) * b) - 8 * ((a - 1) * ((q : Int) * q)) + 4 * (G * ((a - 1) * (q : Int))) - 3 * ((q : Int) * q) - 32 * q - 4 - 4 * (Q * ((a : Int) * a)) ≤ 4 * wide m n i q q := by
  unfold Tgt at h
  rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨0, by decide, fun _ => rfl, fun q => by rw [wide_00 hm (by omega) hb]; exact form_low (j := 0) (j' := 0) (by decide) (by decide) (by decide) q⟩
  · exact ⟨1, by decide, fun h => absurd h (by decide), fun q => by rw [wide_01 hm (by omega) hb]; exact form_low (j := 2) (j' := 1) (by decide) (by decide) (by decide) q⟩
  · exact ⟨2, by decide, fun h => absurd h (by decide), fun q => by rw [wide_02 hm (by omega) hb]; exact form_low (j := 3) (j' := 3) (by decide) (by decide) (by decide) q⟩
  · exact ⟨0, by decide, fun _ => rfl, fun q => by rw [wide_10 hm (by omega) hb]; exact form_low (j := 1) (j' := 1) (by decide) (by decide) (by decide) q⟩
  · exact ⟨1, by decide, fun h => absurd h (by decide), fun q => by rw [wide_11 hm (by omega) hb]; exact form_low (j := 3) (j' := 2) (by decide) (by decide) (by decide) q⟩
  · exact ⟨2, by decide, fun h => absurd h (by decide), fun q => by rw [wide_12 hm (by omega) hb]; exact form_low (j := 4) (j' := 4) (by decide) (by decide) (by decide) q⟩
  · exact ⟨0, by decide, fun _ => rfl, fun q => by rw [wide_20 hm (by omega) hb]; exact form_low (j := 1) (j' := 0) (by decide) (by decide) (by decide) q⟩
  · exact ⟨1, by decide, fun h => absurd h (by decide), fun q => by rw [wide_21 hm (by omega) hb]; exact form_low (j := 2) (j' := 2) (by decide) (by decide) (by decide) q⟩
  · exact ⟨2, by decide, fun h => absurd h (by decide), fun q => by rw [wide_22 hm (by omega) hb]; exact form_low (j := 4) (j' := 3) (by decide) (by decide) (by decide) q⟩
/-- the numbers for `wide_best` -/
theorem form_num {a b k l β u u' M V W Q J J' : Int} (h : W = (k + l) * (b - β) - (a - 1) * (k * (k - J) + l * (l - J')) - k * l + M - Q * (a * a - a - 1)) (h1 : J = u) (h2 : J' = u') (h3 : V = 2 * Q) :
    4 * W = 4 * ((k + l) * b) - 4 * ((k + l) * β) - 4 * ((a - 1) * (k * k + l * l)) + 4 * ((a - 1) * (k * u + l * u')) - 4 * (k * l) + 4 * M - 2 * (V * (a * a - a - 1)) := by
  subst h h1 h2 h3
  grind
/-- **The formula for the best sizes** -/
theorem wide_best {m n a b : Nat} {d μ τ β : Int} (hm : m + 2 = 3 * a) (hd : (n : Int) + d = 3 * b) (hb : 5 ≤ b) (h : Best d μ τ β) {K K' e e' : Nat} (he : (e : Int) = pos (β - τ)) (he' : (e' : Int) = pos (β - μ)) :
    ∃ i k' l' : Nat, i ≤ 2 ∧ (i = 0 → vq μ τ β = 0) ∧ ((k' = K ∧ l' = K') ∨ (k' = K' ∧ l' = K)) ∧ 4 * wide m n i k' l' = 4 * (((K : Int) + K') * b) - 4 * (((K : Int) + K') * β) - 4 * ((a - 1) * ((K : Int) * K + (K' : Int) * K')) + 4 * ((a - 1) * ((K : Int) * pos (β - τ) + (K' : Int) * pos (β - μ))) - 4 * ((K : Int) * K')
      + 4 * (max (kappa e K) (kappa e' K') : Nat) - 2 * (vq μ τ β * ((a : Int) * a - a - 1)) := by
  unfold Best at h
  rcases h with ⟨rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  · have h1 : e = 0 := by rw [show pos (0 - 0) = 0 from rfl] at he; omega
    have h2 : e' = 0 := by rw [show pos (0 - 0) = 0 from rfl] at he'; omega
    subst h1 h2
    exact ⟨0, K, K', by decide, fun _ => rfl, Or.inl ⟨rfl, rfl⟩, form_num (wide_00 hm (by omega) hb K K') rfl rfl rfl⟩
  · have h1 : e = 2 := by rw [show pos (1 - (-1)) = 2 from rfl] at he; omega
    have h2 : e' = 1 := by rw [show pos (1 - 0) = 1 from rfl] at he'; omega
    subst h1 h2
    exact ⟨1, K, K', by decide, fun h => absurd h (by decide), Or.inl ⟨rfl, rfl⟩, form_num (wide_01 hm (by omega) hb K K') rfl rfl rfl⟩
  · have h1 : e = 1 := by rw [show pos (1 - 0) = 1 from rfl] at he; omega
    have h2 : e' = 2 := by rw [show pos (1 - (-1)) = 2 from rfl] at he'; omega
    subst h1 h2
    refine ⟨1, K', K, by decide, fun h => absurd h (by decide), Or.inr ⟨rfl, rfl⟩, form_num (Q := 1) (J := 1) (J' := 2) ?_ rfl rfl rfl⟩
    rw [wide_01 hm (by omega) hb K' K, Nat.max_comm (kappa 1 K)]; unfold form; grind
  · have h1 : e = 3 := by rw [show pos (2 - (-1)) = 3 from rfl] at he; omega
    have h2 : e' = 3 := by rw [show pos (2 - (-1)) = 3 from rfl] at he'; omega
    subst h1 h2
    exact ⟨2, K, K', by decide, fun h => absurd h (by decide), Or.inl ⟨rfl, rfl⟩, form_num (wide_02 hm (by omega) hb K K') rfl rfl rfl⟩
  · have h1 : e = 1 := by rw [show pos (1 - 0) = 1 from rfl] at he; omega
    have h2 : e' = 1 := by rw [show pos (1 - 0) = 1 from rfl] at he'; omega
    subst h1 h2
    exact ⟨0, K, K', by decide, fun _ => rfl, Or.inl ⟨rfl, rfl⟩, form_num (wide_10 hm (by omega) hb K K') rfl rfl rfl⟩
  · have h1 : e = 3 := by rw [show pos (2 - (-1)) = 3 from rfl] at he; omega
    have h2 : e' = 2 := by rw [show pos (2 - 0) = 2 from rfl] at he'; omega
    subst h1 h2
    exact ⟨1, K, K', by decide, fun h => absurd h (by decide), Or.inl ⟨rfl, rfl⟩, form_num (wide_11 hm (by omega) hb K K') rfl rfl rfl⟩
  · have h1 : e = 2 := by rw [show pos (2 - 0) = 2 from rfl] at he; omega
    have h2 : e' = 3 := by rw [show pos (2 - (-1)) = 3 from rfl] at he'; omega
    subst h1 h2
    refine ⟨1, K', K, by decide, fun h => absurd h (by decide), Or.inr ⟨rfl, rfl⟩, form_num (Q := 2) (J := 2) (J' := 3) ?_ rfl rfl rfl⟩
    rw [wide_11 hm (by omega) hb K' K, Nat.max_comm (kappa 2 K)]; unfold form; grind
  · have h1 : e = 4 := by rw [show pos (3 - (-1)) = 4 from rfl] at he; omega
    have h2 : e' = 4 := by rw [show pos (3 - (-1)) = 4 from rfl] at he'; omega
    subst h1 h2
    exact ⟨2, K, K', by decide, fun h => absurd h (by decide), Or.inl ⟨rfl, rfl⟩, form_num (wide_12 hm (by omega) hb K K') rfl rfl rfl⟩
  · have h1 : e = 0 := by rw [show pos (1 - 1) = 0 from rfl] at he; omega
    have h2 : e' = 1 := by rw [show pos (1 - 0) = 1 from rfl] at he'; omega
    subst h1 h2
    refine ⟨0, K', K, by decide, fun _ => rfl, Or.inr ⟨rfl, rfl⟩, form_num (Q := 0) (J := 0) (J' := 1) ?_ rfl rfl rfl⟩
    rw [wide_20 hm (by omega) hb K' K, Nat.max_comm (kappa 0 K)]; unfold form; grind
  · have h1 : e = 1 := by rw [show pos (1 - 0) = 1 from rfl] at he; omega
    have h2 : e' = 0 := by rw [show pos (1 - 1) = 0 from rfl] at he'; omega
    subst h1 h2
    exact ⟨0, K, K', by decide, fun _ => rfl, Or.inl ⟨rfl, rfl⟩, form_num (wide_20 hm (by omega) hb K K') rfl rfl rfl⟩
  · have h1 : e = 2 := by rw [show pos (2 - 0) = 2 from rfl] at he; omega
    have h2 : e' = 2 := by rw [show pos (2 - 0) = 2 from rfl] at he'; omega
    subst h1 h2
    exact ⟨1, K, K', by decide, fun h => absurd h (by decide), Or.inl ⟨rfl, rfl⟩, form_num (wide_21 hm (by omega) hb K K') rfl rfl rfl⟩
  · have h1 : e = 4 := by rw [show pos (3 - (-1)) = 4 from rfl] at he; omega
    have h2 : e' = 3 := by rw [show pos (3 - 0) = 3 from rfl] at he'; omega
    subst h1 h2
    exact ⟨2, K, K', by decide, fun h => absurd h (by decide), Or.inl ⟨rfl, rfl⟩, form_num (wide_22 hm (by omega) hb K K') rfl rfl rfl⟩
  · have h1 : e = 3 := by rw [show pos (3 - 0) = 3 from rfl] at he; omega
    have h2 : e' = 4 := by rw [show pos (3 - (-1)) = 4 from rfl] at he'; omega
    subst h1 h2
    refine ⟨2, K', K, by decide, fun h => absurd h (by decide), Or.inr ⟨rfl, rfl⟩, form_num (Q := 4) (J := 3) (J' := 4) ?_ rfl rfl rfl⟩
    rw [wide_22 hm (by omega) hb K' K, Nat.max_comm (kappa 3 K)]; unfold form; grind
end BookCrossing.Stable
