import BookCrossing.One.Upper
/-!
# Fewer crossings than in the construction of de Klerk, Pasechnik and Salazar for `m = 4, 7, 10, 13, …`

Main results: `crossing_number_one_mod_three` (for `n → ∞` the construction is not even asymptotically optimal) and `crossing_number_one_mod_three_lt` (finite `n`).
-/
namespace BookCrossing.One
open BookCrossing BookCrossing.Check BookCrossing.Blocks

theorem c_eq (d : Nat) : 2 * c d = (d + 1) * (3 * (d + 1) - 1) := by
  have h1 := tri_two d
  have e : 3 * (d + 1) - 1 = 3 * d + 2 := by omega
  rw [e]; unfold c T; grind

/-! ### Large `n` -/
def D (d : Nat) : Nat := 6 * (d * T d) + 19 * T d + 17 * d + 2
theorem D_eq (d : Nat) : 2 * D d + 5 * ((d + 1) * (d + 1)) + 4 = 6 * ((d + 1) * (d + 1) * (d + 1)) + 7 * (d + 1) := by
  have h1 := tri_two d
  unfold D T
  generalize tri d = t at *
  have h2 : d * (2 * t + d) = d * (d * d) := congrArg (d * ·) h1
  grind
/-- the multiplicities that give the least value -/
def best (d : Nat) : Plan (3 * d + 4) :=
  plan d (mult (6 * (d * T d) + 19 * T d + 15 * d + 2) (6 * (d * T d) + 16 * T d + 14 * d + 2) (c d) (c d) (6 * (d * T d) + 16 * T d + 14 * d + 2))
theorem best_length (d : Nat) : (best d).W.length = 3 * D d + 2 := by
  unfold best D
  rw [plan_length]; unfold c; omega
theorem best_ok (d : Nat) : (best d).Ok := plan_ok d _ _ _ _ _ (by omega)
theorem best_value (d : Nat) : dsum (best d).Co (best d).W = ((3 * D d + 2) * (c d * D d) : Nat) := by
  unfold best
  rw [plan_value]
  congr 1
  have h1 := tri_two d
  unfold V D c T
  generalize tri d = t at *
  grind

theorem upper_bound (d n : Nat) : 2 * (3 * D d + 2) * crossings ((best d).drawing n) ≤ c d * D d * ((n + 3 * D d + 1) * (n + 3 * D d + 1)) := by
  have hW := best_length d
  generalize hw : 3 * D d + 2 = w at *
  have w0 : 0 < w := by omega
  have h := Plan.crossings_le (P := best d) (Nat.succ_pos _) (best_ok d) n ((n + w - 1) / w) (by
    rw [hW]
    have := Nat.div_add_mod (n + w - 1) w
    have := Nat.mod_lt (n + w - 1) w0
    omega)
  rw [best_value, hw] at h
  have h1 : w * ((n + w - 1) / w) ≤ n + 3 * D d + 1 := by
    have := Nat.mul_div_le (n + w - 1) w
    omega
  generalize (n + w - 1) / w = Q at *
  have h2 := Nat.mul_le_mul_left (c d * D d) (Nat.mul_le_mul h1 h1)
  have h3 : 2 * crossings ((best d).drawing n) ≤ Q * Q * (w * (c d * D d)) := by exact_mod_cast h
  have h4 := Nat.mul_le_mul_left w h3
  have e1 : w * (2 * crossings ((best d).drawing n)) = 2 * w * crossings ((best d).drawing n) := by grind
  have e2 : w * (Q * Q * (w * (c d * D d))) = c d * D d * (w * Q * (w * Q)) := by grind
  rw [e1, e2] at h4
  exact Nat.le_trans h4 h2

/-- Let `m = 3 a + 1` with `a ≥ 1`, and let `D = (6 a³ - 5 a² + 7 a - 4) / 2`. The 3-page crossing number `c` of `K_{m,n}` satisfies
`c ≤ 3 D / (3 D + 2) * (a (3 a - 1) / 12) * (n + 3 D + 1)²`. -/
theorem _root_.BookCrossing.crossing_number_one_mod_three (a n c D : Nat) (ha : 1 ≤ a) (hD : 2 * D + 5 * (a * a) + 4 = 6 * (a * a * a) + 7 * a) (h : IsBookCrossingNumber (3 * a + 1) n 3 c) :
    4 * (3 * D + 2) * c ≤ a * (3 * a - 1) * D * ((n + 3 * D + 1) * (n + 3 * D + 1)) := by
  obtain ⟨d, rfl⟩ : ∃ d, a = d + 1 := ⟨a - 1, by omega⟩
  have e : D = One.D d := by have := D_eq d; omega
  subst e
  have h1 : c ≤ crossings ((best d).drawing n) := h.2 ((best d).drawing n)
  have h2 := Nat.le_trans (Nat.mul_le_mul_left (2 * (3 * One.D d + 2)) h1) (upper_bound d n)
  rw [← c_eq]
  have h3 := Nat.mul_le_mul_left 2 h2
  have e1 : 2 * (2 * (3 * One.D d + 2) * c) = 4 * (3 * One.D d + 2) * c := by grind
  have e2 : 2 * (One.c d * One.D d * ((n + 3 * One.D d + 1) * (n + 3 * One.D d + 1))) = 2 * One.c d * One.D d * ((n + 3 * One.D d + 1) * (n + 3 * One.D d + 1)) := by grind
  rw [e1, e2] at h3
  exact h3

/-! ### Finite `n` -/
theorem case_one (d p : Nat) (hp : 1 ≤ p) : crossings ((plan d (mult p p 1 0 p)).drawing (p + p + 1 + 0 + p)) + p = c d * (3 * tri p + p) := by
  have h := crossings_mult d p p 1 0 p (by omega)
  have h1 := tri_two p
  have e : V d p p 1 0 p + 2 * p = 2 * (c d * (3 * tri p + p)) + c d * (p + p + 1 + 0 + p) := by
    unfold V
    generalize tri p = q at *
    unfold c
    generalize T d = t at *
    grind
  omega
theorem case_two (d p : Nat) (hp : 1 ≤ p) : crossings ((plan d (mult p p 1 1 p)).drawing (p + p + 1 + 1 + p)) + (2 * p - 1) = c d * (3 * tri p + 2 * p) := by
  have h := crossings_mult d p p 1 1 p (by omega)
  have h1 := tri_two p
  have e : V d p p 1 1 p + 4 * p = 2 * (c d * (3 * tri p + 2 * p)) + c d * (p + p + 1 + 1 + p) + 2 := by
    unfold V
    generalize tri p = q at *
    unfold c
    generalize T d = t at *
    grind
  omega
theorem case_zero (d q : Nat) (hq : d + 1 ≤ q) : crossings ((plan d (mult (q + 1) q 1 1 q)).drawing (q + 1 + q + 1 + 1 + q)) + (2 * (q - d) - 1) = c d * (3 * tri (q + 1)) := by
  have h := crossings_mult d (q + 1) q 1 1 q (by omega)
  have h1 := tri_two (q + 1)
  have e : V d (q + 1) q 1 1 q + 4 * q = 2 * (c d * (3 * tri (q + 1))) + c d * (q + 1 + q + 1 + 1 + q) + 4 * d + 2 := by
    unfold V
    generalize tri (q + 1) = r at *
    unfold c
    generalize T d = t at *
    grind
  omega

/-- If `m ≥ 4` leaves the remainder 1 modulo 3, and if `n ≥ 4` is not divisible by 3 or `n > m`, then the 3-page crossing number of `K_{m,n}` is smaller than
`⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋`. -/
theorem _root_.BookCrossing.crossing_number_one_mod_three_lt (m n c : Nat) (hm : m % 3 = 1) (hm4 : 4 ≤ m) (hn : 4 ≤ n) (h3 : n % 3 ≠ 0 ∨ m < n) (h : IsBookCrossingNumber m n 3 c) :
    c + (if n % 3 = 1 then n / 3 else if n % 3 = 2 then 2 * (n / 3) - 1 else 2 * (n / 3 - m / 3) - 1) ≤ (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = 3 * d + 4 := ⟨m / 3 - 1, by omega⟩
  have e6 : (3 * d + 4 - 1) * (3 * d + 4 - 2) / 6 = One.c d := by
    have h1 := c_eq d
    have e1 : 3 * d + 4 - 1 = 3 * (d + 1) := by omega
    have e2 : 3 * d + 4 - 2 = 3 * (d + 1) - 1 := by omega
    have : (3 * d + 4 - 1) * (3 * d + 4 - 2) = 6 * One.c d := by rw [e1, e2, Nat.mul_assoc, ← h1]; omega
    rw [this]; omega
  have e7 : (3 * d + 4) / 3 = d + 1 := by omega
  rw [e6, e7]
  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hr with hr | hr | hr
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 + q + 1 + 1 + q := ⟨n / 3 - 1, by omega⟩
    have h1 := h.2 ((plan d (mult (q + 1) q 1 1 q)).drawing (q + 1 + q + 1 + 1 + q))
    have h2 := case_zero d q (by omega)
    have h4 := tri_two (q + 1)
    have e8 : (q + 1 + q + 1 + 1 + q - 1) * (q + 1 + q + 1 + 1 + q - 2) / 6 = 3 * tri (q + 1) := by
      have e1 : q + 1 + q + 1 + 1 + q - 1 = 3 * q + 2 := by omega
      have e2 : q + 1 + q + 1 + 1 + q - 2 = 3 * q + 1 := by omega
      have : (3 * q + 2) * (3 * q + 1) = 18 * tri (q + 1) + 2 := by
        generalize tri (q + 1) = r at *; grind
      rw [e1, e2, this]; omega
    rw [e8, ← h2, hr]
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    omega
  · obtain ⟨p, rfl⟩ : ∃ p, n = p + p + 1 + 0 + p := ⟨n / 3, by omega⟩
    have h1 := h.2 ((plan d (mult p p 1 0 p)).drawing (p + p + 1 + 0 + p))
    have h2 := case_one d p (by omega)
    have h4 := tri_two p
    have e8 : (p + p + 1 + 0 + p - 1) * (p + p + 1 + 0 + p - 2) / 6 = 3 * tri p + p := by
      obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
      have e1 : r + 1 + (r + 1) + 1 + 0 + (r + 1) - 1 = 3 * r + 3 := by omega
      have e2 : r + 1 + (r + 1) + 1 + 0 + (r + 1) - 2 = 3 * r + 2 := by omega
      have : (3 * r + 3) * (3 * r + 2) = 6 * (3 * tri (r + 1) + (r + 1)) := by
        generalize tri (r + 1) = s at *; grind
      rw [e1, e2, this]; omega
    rw [e8, ← h2, hr]
    rw [ite_eq_left rfl]
    omega
  · obtain ⟨p, rfl⟩ : ∃ p, n = p + p + 1 + 1 + p := ⟨n / 3, by omega⟩
    have h1 := h.2 ((plan d (mult p p 1 1 p)).drawing (p + p + 1 + 1 + p))
    have h2 := case_two d p (by omega)
    have h4 := tri_two p
    have e8 : (p + p + 1 + 1 + p - 1) * (p + p + 1 + 1 + p - 2) / 6 = 3 * tri p + 2 * p := by
      have e1 : p + p + 1 + 1 + p - 1 = 3 * p + 1 := by omega
      have e2 : p + p + 1 + 1 + p - 2 = 3 * p := by omega
      have : (3 * p + 1) * (3 * p) = 6 * (3 * tri p + 2 * p) := by
        generalize tri p = s at *; grind
      rw [e1, e2, this]; omega
    rw [e8, ← h2, hr]
    rw [ite_eq_right (by decide), ite_eq_left rfl]
    omega
end BookCrossing.One
