import BookCrossing.Square.Sizes
/-!
# Numbers for the comparison of the sizes

The function `16 Y ^ 2 - 24 Y b + b ^ 2` with `Y = a ^ 2` is positive if and only if `b / Y` is less than `12 - 8 √2` (or more than `12 + 8 √2`). It decides about the critical sizes if `n` does not leave the remainder 2 modulo 3.
If `n` leaves the remainder 2, the function `8 Y - 6 b` decides, and the threshold is `4 / 3`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

/-- **The threshold.** `t / u` is less than `4 - 8 √2 / 3`, and `b` is at most `3 t / u` times `Y`. -/
theorem threshold {t u b Y : Int} (ht : 0 ≤ t) (tu : t < u) (h : 72 * (t * u) < 16 * (u * u) + 9 * (t * t)) (hb : u * b ≤ 3 * (t * Y) + u) (hY : 48 * (u * u) ≤ Y) (hY' : 100 ≤ Y) :
    100 * b ≤ 70 * Y ∧ Y * Y ≤ 2 * (u * u * (16 * (Y * Y) - 24 * (Y * b) + b * b)) := by
  have u0 : 0 < u := by omega
  have tu0 := Int.mul_nonneg ht (by omega : 0 ≤ u)
  have small : 100 * t ≤ 23 * u := by
    refine Int.not_lt.1 fun g => ?_
    have p1 := Int.mul_nonneg (by omega : 0 ≤ 100 * t - 23 * u) (by omega : 0 ≤ u - t)
    have p2 := Int.mul_nonneg (by omega : 0 ≤ u) (by omega : 0 ≤ 100 * t - 23 * u)
    have e1 : (100 * t - 23 * u) * (u - t) = 123 * (t * u) - 100 * (t * t) - 23 * (u * u) := by grind
    have e2 : u * (100 * t - 23 * u) = 100 * (t * u) - 23 * (u * u) := by grind
    omega
  have tY := Int.mul_le_mul_of_nonneg_right small (by omega : 0 ≤ Y)
  rw [Int.mul_assoc, Int.mul_assoc] at tY
  have r1 : 100 * b ≤ 70 * Y := by
    refine Int.le_of_mul_le_mul_left (a := u) ?_ u0
    have := Int.mul_le_mul_of_nonneg_left hY' (by omega : 0 ≤ u)
    have e1 : u * (100 * b) = 100 * (u * b) := Int.mul_left_comm _ _ _
    have e2 : u * (70 * Y) = 70 * (u * Y) := Int.mul_left_comm _ _ _
    rw [e1, e2]; omega
  refine ⟨r1, ?_⟩
  -- the function is decreasing
  obtain ⟨z, hz⟩ : ∃ z, z = u * b := ⟨_, rfl⟩
  obtain ⟨z1, hz1⟩ : ∃ z1, z1 = 3 * (t * Y) + u := ⟨_, rfl⟩
  have uY := Int.mul_le_mul_of_nonneg_left hY' (by omega : 0 ≤ u)
  have zu : 100 * z ≤ 70 * (u * Y) := by
    have := Int.mul_le_mul_of_nonneg_left r1 (by omega : 0 ≤ u)
    have e1 : u * (100 * b) = 100 * (u * b) := Int.mul_left_comm _ _ _
    have e2 : u * (70 * Y) = 70 * (u * Y) := Int.mul_left_comm _ _ _
    rw [e1, e2] at this; omega
  have p := Int.mul_nonneg (by omega : 0 ≤ z1 - z) (by omega : 0 ≤ 24 * (u * Y) - z - z1)
  have e1 : (z1 - z) * (24 * (u * Y) - z - z1) = (16 * (u * u) * (Y * Y) - 24 * (u * Y) * z + z * z) - (16 * (u * u) * (Y * Y) - 24 * (u * Y) * z1 + z1 * z1) := by grind
  have e2 : 16 * (u * u) * (Y * Y) - 24 * (u * Y) * z + z * z = u * u * (16 * (Y * Y) - 24 * (Y * b) + b * b) := by rw [hz]; grind
  have e3 : 16 * (u * u) * (Y * Y) - 24 * (u * Y) * z1 + z1 * z1 = (16 * (u * u) + 9 * (t * t) - 72 * (t * u)) * (Y * Y) - 24 * (u * u * Y) + 6 * (t * u * Y) + u * u := by rw [hz1]; grind
  have q1 := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ 16 * (u * u) + 9 * (t * t) - 72 * (t * u)) (mul_self_nonneg Y)
  have q2 := Int.mul_le_mul_of_nonneg_right hY (by omega : 0 ≤ Y)
  have q3 := Int.mul_nonneg tu0 (by omega : 0 ≤ Y)
  have q4 := mul_self_nonneg u
  have e4 : 48 * (u * u) * Y = 48 * (u * u * Y) := Int.mul_assoc _ _ _
  rw [e4] at q2
  rw [e1, e2, e3] at p
  omega
/-- the threshold for the remainder 2 -/
theorem threshold_two {t u b Y : Int} (tu : 9 * t < 4 * u) (hb : u * b ≤ 3 * (t * Y) + u) (u0 : 1 ≤ u) (hY : 6 * u ≤ Y) : 100 * b ≤ 134 * Y ∧ Y ≤ u * (8 * Y - 6 * b) := by
  have tY := Int.mul_le_mul_of_nonneg_right (by omega : 9 * t ≤ 4 * u - 1) (by omega : 0 ≤ Y)
  have e0 : 9 * t * Y = 9 * (t * Y) := Int.mul_assoc _ _ _
  have e1 : (4 * u - 1) * Y = 4 * (u * Y) - Y := by grind
  have e2 : u * (8 * Y - 6 * b) = 8 * (u * Y) - 6 * (u * b) := by grind
  rw [e0, e1] at tY
  refine ⟨?_, by rw [e2]; omega⟩
  have : 3 * b ≤ 4 * Y := by
    refine Int.le_of_mul_le_mul_left (a := u) ?_ (by omega)
    have e3 : u * (3 * b) = 3 * (u * b) := Int.mul_left_comm _ _ _
    have e4 : u * (4 * Y) = 4 * (u * Y) := Int.mul_left_comm _ _ _
    rw [e3, e4]; omega
  omega
/-- the numbers of special edges are at most `√(0.34 b)` -/
theorem spec_small {a b k δ : Int} (ha : 1 ≤ a) (hk : 0 ≤ k) (h : 2 * (a * k) ≤ b + δ) (hδ : 1000 * δ ≤ b) (hb : 0 ≤ b) (h7 : 100 * b ≤ 134 * (a * a)) : 100 * (k * k) ≤ 34 * b := by
  refine Int.le_of_mul_le_mul_left (a := a * a) ?_ (Int.mul_pos (by omega) (by omega))
  have p0 := Int.mul_nonneg (by omega : 0 ≤ a) hk
  have p := Int.mul_le_mul (by omega : 2000 * (a * k) ≤ 1001 * b) (by omega : 2000 * (a * k) ≤ 1001 * b) (by omega) (by omega)
  have q := Int.mul_le_mul_of_nonneg_right h7 hb
  have e1 : 2000 * (a * k) * (2000 * (a * k)) = 4000000 * (a * a * (k * k)) := by grind
  have e2 : 1001 * b * (1001 * b) = 1002001 * (b * b) := by grind
  have e3 : 134 * (a * a) * b = 134 * (a * a * b) := Int.mul_assoc _ _ _
  have e4 : 100 * b * b = 100 * (b * b) := Int.mul_assoc _ _ _
  have e5 : a * a * (100 * (k * k)) = 100 * (a * a * (k * k)) := Int.mul_left_comm _ _ _
  have e6 : a * a * (34 * b) = 34 * (a * a * b) := Int.mul_left_comm _ _ _
  have bb := mul_self_nonneg b
  rw [e1, e2] at p
  rw [e3, e4] at q
  rw [e5, e6]
  omega
/-- the square of the number of special edges is close to its best value -/
theorem near_sq {a b M k0 δ : Int} (ha : 1 ≤ a) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (δb : δ ≤ b) (hb : 2 * a ≤ b) (hY : b ≤ 3 * (a * a)) (h1 : 2 * (a * M) ≤ b + δ) (h3 : b ≤ 2 * (a * k0) + 2 * a) : M * M ≤ k0 * k0 + 3 * δ + 3 * a := by
  have Y0 := Int.mul_pos (by omega : 0 < a) (by omega : 0 < a)
  refine Int.le_of_mul_le_mul_left (a := a * a) ?_ Y0
  have aM := Int.mul_nonneg (by omega : 0 ≤ a) hM
  have q1 := Int.mul_le_mul (by omega : b - 2 * a ≤ 2 * (a * k0)) (by omega : b - 2 * a ≤ 2 * (a * k0)) (by omega) (by omega)
  have q2 := Int.mul_le_mul h1 h1 (by omega) (by omega)
  have q3 := Int.mul_le_mul_of_nonneg_right δb hδ
  have q4 := Int.mul_le_mul_of_nonneg_right hY hδ
  have q5 := Int.mul_le_mul_of_nonneg_right hY (by omega : 0 ≤ a)
  have q6 := Int.mul_nonneg (by omega : 0 ≤ a * a) hδ
  have e1 : 2 * (a * k0) * (2 * (a * k0)) = 4 * (a * a * (k0 * k0)) := by grind
  have e2 : (b - 2 * a) * (b - 2 * a) = b * b - 4 * (b * a) + 4 * (a * a) := by grind
  have e3 : 2 * (a * M) * (2 * (a * M)) = 4 * (a * a * (M * M)) := by grind
  have e4 : (b + δ) * (b + δ) = b * b + 2 * (b * δ) + δ * δ := by grind
  have e5 : 3 * (a * a) * δ = 3 * (a * a * δ) := Int.mul_assoc _ _ _
  have e6 : 3 * (a * a) * a = 3 * (a * a * a) := Int.mul_assoc _ _ _
  have e7 : a * a * (k0 * k0 + 3 * δ + 3 * a) = a * a * (k0 * k0) + 3 * (a * a * δ) + 3 * (a * a * a) := by grind
  rw [e1, e2] at q1
  rw [e3, e4] at q2
  rw [e5] at q4
  rw [e6] at q5
  rw [e7]
  omega
/-- the integer part of `b / x` -/
theorem part_num {x b : Int} (hx : 1 ≤ x) (hb : 0 ≤ b) : ∃ δ : Int, 0 ≤ δ ∧ x * δ ≤ b ∧ ∀ y : Int, x * y ≤ b → y ≤ δ := by
  have e1 := Int.mul_ediv_add_emod b x
  have e2 := Int.emod_nonneg b (by omega : x ≠ 0)
  have e3 := Int.emod_lt_of_pos b (by omega : 0 < x)
  refine ⟨b / x, Int.ediv_nonneg hb (by omega), by omega, fun y hy => Int.not_lt.1 fun g => ?_⟩
  have := Int.mul_le_mul_of_nonneg_left (by omega : b / x + 1 ≤ y) (by omega : 0 ≤ x)
  rw [Int.mul_add, Int.mul_one] at this; omega
/-- the surplus is small against `a b` -/
theorem surplus_small {x a b S : Int} (hx : 1000 ≤ x) (ha : 1 ≤ a) (hb : 1 ≤ b) (hY : b ≤ 3 * (a * a)) (hS : 0 ≤ S) (h : x * x * (a * S) ≤ b * b) : 5 * (x * S) < a * b := by
  have ab := Int.mul_pos (by omega : 0 < a) (by omega : 0 < b)
  have s1 : x * x * S ≤ 3 * (a * b) := by
    refine Int.le_of_mul_le_mul_left (a := a) ?_ (by omega)
    have := Int.mul_le_mul_of_nonneg_right hY (by omega : 0 ≤ b)
    have e1 : a * (x * x * S) = x * x * (a * S) := Int.mul_left_comm _ _ _
    have e2 : a * (3 * (a * b)) = 3 * (a * a) * b := by grind
    rw [e1, e2]; omega
  rcases (by omega : S = 0 ∨ 1 ≤ S) with g | g
  · rw [g]; omega
  · have q1 := Int.mul_pos (by omega : 0 < x) (by omega : 0 < S)
    have q2 := Int.mul_le_mul_of_nonneg_right hx (Int.le_of_lt q1)
    rw [Int.mul_assoc] at s1; omega
/-- the comparison of the drawing with the formula for `k0` special edges at both corners -/
theorem compare_num {T C w cr mx a b k l k0 G u u' β δ P bo : Int} (hk : 0 ≤ k) (hl : 0 ≤ l) (hu : 0 ≤ u) (hu' : 0 ≤ u') (hG : 0 ≤ G)
    (m1 : T + 4 * ((a - 1) * (k * k + l * l)) - 4 * ((k + l) * b) - 4 * ((a - 1) * (k * u + l * u')) + 4 * ((k + l) * β) + 4 * (k * l) + P ≤ 4 * C + cr + 4 * mx)
    (m2 : 4 * C + 4 * w < T) (m3 : 2 * (k0 * b) - 2 * ((a - 1) * (k0 * k0)) + G * ((a - 1) * k0) - 2 * k0 - k0 * k0 + bo ≤ w)
    (quad : -(8 * a) ≤ 4 * (a * (k * k + l * l)) - 4 * ((k + l) * b) + 8 * (k0 * b) - 8 * (a * (k0 * k0))) (h1 : 2 * (a * k) ≤ b + δ) (h2 : 2 * (a * l) ≤ b + δ) (h3 : b ≤ 2 * (a * k0) + 2 * a) :
    P + 2 * (G * b) - 2 * ((b + δ) * (u + u')) + 4 * (k0 * k0) + 4 * bo - 4 * (k * k + l * l - k * l) + 4 * ((k + l) * β) < cr + 4 * mx + 8 * a + 4 * (G * (a + k0)) + 8 * k0 := by
  have p1 := Int.mul_le_mul_of_nonneg_right h1 hu
  have p2 := Int.mul_le_mul_of_nonneg_right h2 hu'
  have p3 := Int.mul_le_mul_of_nonneg_left h3 hG
  have p4 := Int.mul_nonneg hk hu
  have p5 := Int.mul_nonneg hl hu'
  have e1 : 2 * (a * k) * u = 2 * (a * (k * u)) := by grind
  have e2 : 2 * (a * l) * u' = 2 * (a * (l * u')) := by grind
  have e3 : (b + δ) * (u + u') = (b + δ) * u + (b + δ) * u' := Int.mul_add _ _ _
  have e4 : (a - 1) * (k * u + l * u') = a * (k * u) + a * (l * u') - k * u - l * u' := by grind
  have e5 : (a - 1) * (k * k + l * l) = a * (k * k + l * l) - k * k - l * l := by grind
  have e6 : (a - 1) * (k0 * k0) = a * (k0 * k0) - k0 * k0 := by grind
  have e7 : G * ((a - 1) * k0) = G * (a * k0) - G * k0 := by grind
  have e8 : G * (2 * (a * k0) + 2 * a) = 2 * (G * (a * k0)) + 2 * (G * a) := by grind
  have e9 : G * (a + k0) = G * a + G * k0 := Int.mul_add _ _ _
  rw [e1] at p1
  rw [e2] at p2
  rw [e8] at p3
  rw [e4, e5] at m1
  rw [e6, e7] at m3
  rw [e3, e9]
  omega
/-- **The critical sizes**: the drawing is not better than the formula below the threshold. -/
theorem crit_num {a b δ M k0 P cr x : Int} (ha : 1 ≤ a) (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hx : 1 ≤ x) (hb : 2 * a ≤ b) (hY : b ≤ a * a) (xδ : x * δ ≤ b) (xa : x * a ≤ a * a) (xc : x * cr ≤ a * a)
    (h1 : 2 * (a * M) ≤ b + δ) (h2 : 2 * (a * k0) ≤ b) (h3 : b ≤ 2 * (a * k0) + 2 * a) (hP : 4 * ((x - 6) * (a * a)) ≤ x * P) (h : P - 6 * b - 8 * δ + 6 * (k0 * k0) - 5 * (M * M) ≤ 12 * a + 14 * k0 + cr) :
    x * (16 * (a * a * (a * a)) - 24 * (a * a * b) + b * b) ≤ 247 * (a * a * (a * a)) := by
  obtain ⟨Y, hY'⟩ : ∃ Y, Y = a * a := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := by rw [hY']; exact mul_self_nonneg a
  have b0 : 0 ≤ b := by omega
  -- the squares
  have q1 := Int.mul_le_mul (by omega : b - 2 * a ≤ 2 * (a * k0)) (by omega : b - 2 * a ≤ 2 * (a * k0)) (by omega) (by omega)
  have aM := Int.mul_nonneg (by omega : 0 ≤ a) hM
  have q2 := Int.mul_le_mul h1 h1 (by omega) (by omega)
  have e1 : 2 * (a * k0) * (2 * (a * k0)) = 4 * (Y * (k0 * k0)) := by rw [hY']; grind
  have e2 : (b - 2 * a) * (b - 2 * a) = b * b - 4 * (a * b) + 4 * Y := by rw [hY']; grind
  have e3 : 2 * (a * M) * (2 * (a * M)) = 4 * (Y * (M * M)) := by rw [hY']; grind
  have e4 : (b + δ) * (b + δ) = b * b + 2 * (b * δ) + δ * δ := by grind
  rw [e1, e2] at q1
  rw [e3, e4] at q2
  -- `k0` is at most `a / 2`
  have k2 : 2 * k0 ≤ a := by
    refine Int.le_of_mul_le_mul_left (a := a) ?_ (by omega)
    have : a * (2 * k0) = 2 * (a * k0) := Int.mul_left_comm _ _ _
    omega
  -- everything times `4 Y`
  have q3 := Int.mul_le_mul_of_nonneg_left h Y0
  have q4 := Int.mul_le_mul_of_nonneg_left k2 Y0
  have e5 : Y * (P - 6 * b - 8 * δ + 6 * (k0 * k0) - 5 * (M * M)) = Y * P - 6 * (Y * b) - 8 * (Y * δ) + 6 * (Y * (k0 * k0)) - 5 * (Y * (M * M)) := by grind
  have e6 : Y * (12 * a + 14 * k0 + cr) = 12 * (Y * a) + 14 * (Y * k0) + Y * cr := by grind
  have e7 : Y * (2 * k0) = 2 * (Y * k0) := Int.mul_left_comm _ _ _
  rw [e5, e6] at q3
  rw [e7] at q4
  have r : 4 * (Y * P) - 24 * (Y * b) + b * b ≤ 24 * (a * b) + 32 * (Y * δ) + 10 * (b * δ) + 5 * (δ * δ) + 4 * (Y * cr) + 76 * (Y * a) := by omega
  -- everything times `x`
  have r2 := Int.mul_le_mul_of_nonneg_left r (by omega : 0 ≤ x)
  have s1 := Int.mul_le_mul_of_nonneg_left hP Y0
  have s2 := Int.mul_le_mul_of_nonneg_right xa b0
  have s3 := Int.mul_le_mul_of_nonneg_left xδ Y0
  have s4 := Int.mul_le_mul_of_nonneg_left xδ b0
  have s5 := Int.mul_le_mul_of_nonneg_right xδ hδ
  have s6 := Int.mul_le_mul_of_nonneg_left xc Y0
  have s7 := Int.mul_le_mul_of_nonneg_left xa Y0
  have δb : δ ≤ b := by have := Int.mul_le_mul_of_nonneg_right hx hδ; omega
  have s8 := Int.mul_le_mul_of_nonneg_left δb b0
  have s9 := Int.mul_le_mul_of_nonneg_left hY Y0
  have s10 := Int.mul_le_mul_of_nonneg_right hY b0
  have f1 : x * (4 * (Y * P) - 24 * (Y * b) + b * b) = 4 * (Y * (x * P)) + x * (b * b - 24 * (Y * b)) := by grind
  have f2 : x * (24 * (a * b) + 32 * (Y * δ) + 10 * (b * δ) + 5 * (δ * δ) + 4 * (Y * cr) + 76 * (Y * a)) = 24 * (x * a * b) + 32 * (Y * (x * δ)) + 10 * (b * (x * δ)) + 5 * (x * δ * δ) + 4 * (Y * (x * cr)) + 76 * (Y * (x * a)) := by grind
  have f3 : Y * (4 * ((x - 6) * (a * a))) = 4 * (x * (Y * Y)) - 24 * (Y * Y) := by rw [hY']; grind
  have f4 : x * (16 * (Y * Y) - 24 * (Y * b) + b * b) = 16 * (x * (Y * Y)) + x * (b * b - 24 * (Y * b)) := by grind
  rw [f1, f2] at r2
  rw [f3] at s1
  rw [← hY'] at s2 s6 s7 s9 s10 ⊢
  rw [f4]
  omega
/-- **The critical sizes for the remainder 2** -/
theorem crit_two {a b δ P cr x u : Int} (hx : 1 ≤ x) (xu : 500 * u ≤ x) (u0 : 1 ≤ u) (hY : b ≤ 3 * (a * a)) (Y0 : 0 < a * a) (xδ : x * δ ≤ b) (xa : x * a ≤ a * a) (xc : x * cr ≤ b)
    (hP : 8 * ((x - 6) * (a * a)) ≤ x * P) (h : P - 6 * b ≤ 25 * δ + cr + 52 * a) (thr : a * a ≤ u * (8 * (a * a) - 6 * b)) : False := by
  have r := Int.mul_le_mul_of_nonneg_left h (by omega : 0 ≤ x)
  have e1 : x * (P - 6 * b) = x * P - 6 * (x * b) := by grind
  have e2 : x * (25 * δ + cr + 52 * a) = 25 * (x * δ) + x * cr + 52 * (x * a) := by grind
  have e3 : 8 * ((x - 6) * (a * a)) = 8 * (x * (a * a)) - 48 * (a * a) := by grind
  have e4 : x * (8 * (a * a) - 6 * b) = 8 * (x * (a * a)) - 6 * (x * b) := by grind
  rw [e1, e2] at r
  rw [e3] at hP
  have r2 : x * (8 * (a * a) - 6 * b) ≤ 178 * (a * a) := by omega
  have t1 := Int.mul_le_mul_of_nonneg_left thr (by omega : 0 ≤ x)
  have t2 := Int.mul_le_mul_of_nonneg_left r2 (by omega : 0 ≤ u)
  have t3 := Int.mul_le_mul_of_nonneg_right xu (Int.le_of_lt Y0)
  have t4 := Int.mul_pos (by omega : 0 < u) Y0
  have e5 : x * (u * (8 * (a * a) - 6 * b)) = u * (x * (8 * (a * a) - 6 * b)) := Int.mul_left_comm _ _ _
  have e6 : u * (178 * (a * a)) = 178 * (u * (a * a)) := Int.mul_left_comm _ _ _
  have e7 : 500 * u * (a * a) = 500 * (u * (a * a)) := Int.mul_assoc _ _ _
  rw [e5] at t1
  rw [e6] at t2
  rw [e7] at t3
  omega
/-- the conclusion for the critical sizes if `n` does not leave the remainder 2 -/
theorem crit_fin {a b δ W k0 P cr x u k l β mx bo G g : Int} (hx : 1 ≤ x) (xu : 500 * (u * u) ≤ x) (u0 : 1 ≤ u) (ha : 1 ≤ a) (hδ : 0 ≤ δ) (hW : 0 ≤ W) (h0 : 0 ≤ k0) (hb : 2 * a ≤ b) (hY : 100 * b ≤ 70 * (a * a)) (xδ : x * δ ≤ b) (xa : x * a ≤ a * a) (xc : x * cr ≤ b)
    (h1 : 2 * (a * W) ≤ b + δ) (h2 : 2 * (a * k0) ≤ b) (h3 : b ≤ 2 * (a * k0) + 2 * a) (hP : 4 * ((x - 6) * (a * a)) ≤ x * P) (thr : a * a * (a * a) ≤ 2 * (u * u * (16 * (a * a * (a * a)) - 24 * (a * a * b) + b * b)))
    (hG : G = 0 ∨ G = 1) (hg : g = G + 3) (hbo : 2 * bo = k0 * k0 - k0) (βkl : 0 ≤ (k + l) * β) (hM : k * k + l * l - k * l ≤ W * W) (hmx : 4 * mx ≤ W * W)
    (cn : P + 2 * (G * b) - 2 * ((b + δ) * g) + 4 * (k0 * k0) + 4 * bo - 4 * (k * k + l * l - k * l) + 4 * ((k + l) * β) < cr + 4 * mx + 8 * a + 4 * (G * (a + k0)) + 8 * k0) : False := by
  have cn2 : P - 6 * b - 8 * δ + 6 * (k0 * k0) - 5 * (W * W) ≤ 12 * a + 14 * k0 + cr := by
    subst hg
    rcases hG with rfl | rfl
    · have e3 : (b + δ) * (0 + 3) = 3 * b + 3 * δ := by grind
      rw [e3] at cn; omega
    · have e3 : (b + δ) * (1 + 3) = 4 * b + 4 * δ := by grind
      rw [e3] at cn; omega
  have fin := crit_num ha hδ hW hx hb (by omega) xδ xa (by omega) h1 h2 h3 hP cn2
  have Y0 := Int.mul_pos (by omega : 0 < a) (by omega : 0 < a)
  have Y4 := Int.mul_pos Y0 Y0
  generalize a * a = Y at *
  have t1 := Int.mul_le_mul_of_nonneg_left thr (by omega : 0 ≤ x)
  have t4 : 0 < u * u := Int.mul_pos (by omega) (by omega)
  have t2 := Int.mul_le_mul_of_nonneg_left fin (Int.le_of_lt t4)
  have t3 := Int.mul_le_mul_of_nonneg_right xu (Int.le_of_lt Y4)
  have t5 := Int.mul_pos t4 Y4
  have e3 : x * (2 * (u * u * (16 * (Y * Y) - 24 * (Y * b) + b * b))) = 2 * (u * u * (x * (16 * (Y * Y) - 24 * (Y * b) + b * b))) := by grind
  have e4 : u * u * (247 * (Y * Y)) = 247 * (u * u * (Y * Y)) := Int.mul_left_comm _ _ _
  have e5 : 500 * (u * u) * (Y * Y) = 500 * (u * u * (Y * Y)) := Int.mul_assoc _ _ _
  rw [e3] at t1
  rw [e4] at t2
  rw [e5] at t3
  omega
/-- the conclusion for the critical sizes if `n` leaves the remainder 2 -/
theorem crit_fin_two {a b δ W k0 P cr x u k l β mx bo G g : Int} (hx : 1 ≤ x) (xu : 500 * (u * u) ≤ x) (u0 : 1 ≤ u) (ha : 1 ≤ a) (hY : b ≤ 3 * (a * a)) (Y0 : 0 < a * a) (xδ : x * δ ≤ b) (xa : x * a ≤ a * a) (xc : x * cr ≤ b)
    (hP : 8 * ((x - 6) * (a * a)) ≤ x * P) (thr : a * a ≤ u * (8 * (a * a) - 6 * b)) (hG : G = 2) (hg : g = G + 3) (hbo : k0 * k0 - 2 * k0 - 2 ≤ 4 * bo) (βkl : 0 ≤ (k + l) * β) (hM : k * k + l * l - k * l ≤ W * W) (hmx : 4 * mx ≤ W * W)
    (near : W * W ≤ k0 * k0 + 3 * δ + 3 * a) (ka : k0 ≤ a)
    (cn : P + 2 * (G * b) - 2 * ((b + δ) * g) + 4 * (k0 * k0) + 4 * bo - 4 * (k * k + l * l - k * l) + 4 * ((k + l) * β) < cr + 4 * mx + 8 * a + 4 * (G * (a + k0)) + 8 * k0) : False := by
  subst hg hG
  have e3 : (b + δ) * (2 + 3) = 5 * b + 5 * δ := by grind
  rw [e3] at cn
  have uu : u ≤ u * u := by have := Int.mul_le_mul_of_nonneg_left u0 (by omega : 0 ≤ u); omega
  exact crit_two hx (by omega) u0 hY Y0 xδ xa xc hP (by omega) thr
/-- the cost of the pairs of vertices in terms of `b` -/
theorem pay_num {V x P Y b w c1 c3 : Int} (hx : 600 ≤ x) (Y0 : 0 ≤ Y) (b0 : 0 ≤ b) (V0 : 0 ≤ V) (hP : V * ((x - 6) * Y) ≤ x * P) (hc3 : 0 < c3) (hb : c1 * b ≤ c3 * Y) (hV : (21 * w + 14) * (10 * c3) ≤ 99 * (V * c1)) : (21 * w + 14) * b ≤ 10 * P := by
  have VY := Int.mul_nonneg V0 Y0
  have p1 : 99 * (V * Y) ≤ 100 * P := by
    refine Int.le_of_mul_le_mul_left (a := x) ?_ (by omega)
    have := Int.mul_le_mul_of_nonneg_right (by omega : 99 * x ≤ 100 * (x - 6)) VY
    have e1 : 99 * x * (V * Y) = x * (99 * (V * Y)) := by grind
    have e2 : 100 * (x - 6) * (V * Y) = 100 * (V * ((x - 6) * Y)) := by grind
    have e3 : x * (100 * P) = 100 * (x * P) := Int.mul_left_comm _ _ _
    rw [e1, e2] at this
    rw [e3]; omega
  have p2 := Int.mul_le_mul_of_nonneg_left hb V0
  have p3 := Int.mul_le_mul_of_nonneg_right hV b0
  have p4 := Int.mul_le_mul_of_nonneg_left p1 (by omega : 0 ≤ c3)
  refine Int.le_of_mul_le_mul_left (a := 10 * c3) ?_ (by omega)
  have e1 : 10 * c3 * ((21 * w + 14) * b) = (21 * w + 14) * (10 * c3) * b := by grind
  have e2 : 99 * (V * c1) * b = 99 * (V * (c1 * b)) := by grind
  have e3 : c3 * (99 * (V * Y)) = 99 * (V * (c3 * Y)) := by grind
  have e4 : 10 * c3 * (10 * P) = c3 * (100 * P) := by grind
  rw [e1, e4]
  rw [e2] at p3
  rw [e3] at p4
  omega
/-- **All other sizes**, except for the best ones -/
theorem other_num {a b δ M k l k0 P cr mx G g β H : Int} (ha : 1 ≤ a) (hδ : 1000 * δ ≤ b) (δ0 : 0 ≤ δ) (h0 : 0 ≤ k0) (ka : k0 ≤ a) (hb : 100000 * a ≤ b) (hG : 0 ≤ G ∧ G ≤ 2) (hg : 0 ≤ g)
    (kb : 100 * (k * k) ≤ 34 * b) (lb : 100 * (l * l) ≤ 34 * b) (hk : 0 ≤ k) (hl : 0 ≤ l) (Mb : 100 * (M * M) ≤ 34 * b) (hmx : 2 * mx ≤ M * M) (hM : k * k + l * l - k * l ≤ M * M) (near : M * M ≤ k0 * k0 + 3 * δ + 3 * a)
    (hcr : 1000 * cr ≤ b) (hH : 10000000000 * (H * H) ≤ b) (hβ : -H ≤ β) (P0 : 0 ≤ P) (hP : g + 1 ≤ G ∨ (G ≤ g ∧ (21 * (g - G) + 14) * b ≤ 10 * P))
    (h : P + 2 * (G * b) - 2 * ((b + δ) * g) + 4 * (k0 * k0) - 4 * (k * k + l * l - k * l) + 4 * ((k + l) * β) < cr + 4 * mx + 8 * a + 4 * (G * (a + k0)) + 8 * k0) : False := by
  have b0 : 0 ≤ b := by omega
  -- the special edges
  have s2 : -(2 * b) ≤ 1000 * ((k + l) * β) := by
    have p1 := mul_self_nonneg (k - 10000 * H)
    have p2 := mul_self_nonneg (l - 10000 * H)
    have p3 := Int.mul_nonneg (by omega : 0 ≤ k + l) (by omega : 0 ≤ β + H)
    have e1 : (k - 10000 * H) * (k - 10000 * H) = k * k - 20000 * (k * H) + 100000000 * (H * H) := by grind
    have e2 : (l - 10000 * H) * (l - 10000 * H) = l * l - 20000 * (l * H) + 100000000 * (H * H) := by grind
    have e3 : (k + l) * (β + H) = (k + l) * β + k * H + l * H := by grind
    omega
  have s3 : G * (a + k0) ≤ 2 * (a + k0) := Int.mul_le_mul_of_nonneg_right hG.2 (by omega)
  have main : P + 2 * (G * b) - 2 * ((b + δ) * g) < b := by omega
  rcases hP with f | ⟨f1, f2⟩
  · -- fewer edges save something
    rcases (by omega : g = 0 ∨ g = 1) with e | e
    · subst e
      have := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ G) b0
      rw [Int.mul_zero] at main; omega
    · subst e
      have : G = 2 := by omega
      subst this
      omega
  · -- the pairs cost more
    obtain ⟨w, hw⟩ : ∃ w, w = g - G := ⟨_, rfl⟩
    have g1 : g = w + G := by omega
    subst g1
    rw [show w + G - G = w by omega] at f2
    have p5 := Int.mul_le_mul_of_nonneg_left hδ (by omega : 0 ≤ w)
    have p6 : G * δ ≤ 2 * δ := Int.mul_le_mul_of_nonneg_right hG.2 δ0
    have wb := Int.mul_nonneg (by omega : 0 ≤ w) b0
    have e6 : (21 * w + 14) * b = 21 * (w * b) + 14 * b := by grind
    have e8 : (b + δ) * (w + G) = w * b + G * b + w * δ + G * δ := by grind
    have e9 : w * (1000 * δ) = 1000 * (w * δ) := Int.mul_left_comm _ _ _
    rw [e6] at f2
    rw [e9] at p5
    rw [e8] at main
    omega
end BookCrossing.Stable
