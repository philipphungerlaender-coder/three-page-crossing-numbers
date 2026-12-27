import BookCrossing.One.Main
import BookCrossing.Flag.Upper
/-! # How far the construction is from optimal for `m ≡ 1 (mod 3)`

If the third and the fourth type occur `k` times each, at least `2 k b - (2 a + 1) k²` crossings are saved, where `m = 3 a + 1` and `b = ⌊n / 3⌋`. The best `k` is the integer next to
`b / (2 a + 1)`, and the saving is about `n² / (6 m)` if `n / m` is large. -/
namespace BookCrossing.One
open BookCrossing BookCrossing.Check BookCrossing.Num BookCrossing.Blocks

/-- the number of crossings if the multiplicities are `b, p, k, k, q` -/
theorem crossings_pair (d b p k q : Nat) (h : 0 < b + p + k + k + q) :
    crossings ((plan d (mult b p k k q)).drawing (b + p + k + k + q)) + (d + 1) * (k * (p + q)) = c d * (tri b + tri (p + k) + tri (q + k)) + 2 * d * (k * b) + k * k := by
  have h1 := crossings_mult d b p k k q h
  have t0 := tri_two b
  have t1 := tri_two (p + k)
  have t2 := tri_two (q + k)
  have e : V d b p k k q + 2 * ((d + 1) * (k * (p + q))) = 2 * (c d * (tri b + tri (p + k) + tri (q + k)) + 2 * d * (k * b) + k * k) + c d * (b + p + k + k + q) := by
    unfold V
    generalize tri b = s0 at *
    generalize tri (p + k) = s1 at *
    generalize tri (q + k) = s2 at *
    unfold c
    generalize T d = t at *
    grind
  omega

/-- the saving with the best `k` -/
theorem saving (d b y z : Nat) (hy : b ≤ y) (hz : b ≤ z) (hb : 1 ≤ b) : ∃ D : BookDrawing (3 * d + 4) (b + y + z) 3,
    4 * (2 * d + 3) * crossings D + 4 * (b * b) ≤ 4 * (2 * d + 3) * (c d * (tri b + tri y + tri z)) + (2 * d + 3) * (2 * d + 3) := by
  have hk2 : 2 * (2 * d + 3) * ((2 * b + (2 * d + 3)) / (2 * (2 * d + 3))) ≤ 2 * b + (2 * d + 3) := Nat.mul_div_le _ _
  have hk3 : 2 * b + (2 * d + 3) < 2 * (2 * d + 3) * ((2 * b + (2 * d + 3)) / (2 * (2 * d + 3)) + 1) := Nat.lt_mul_div_succ _ (by omega)
  generalize (2 * b + (2 * d + 3)) / (2 * (2 * d + 3)) = k at *
  have hkb : k ≤ b := by
    rcases Nat.lt_or_ge b k with g | g
    · exfalso
      have g1 : 2 * (2 * d + 3) * (b + 1) ≤ 2 * (2 * d + 3) * k := Nat.mul_le_mul_left _ g
      have g2 : 2 * (2 * d + 3) * 1 ≤ 2 * (2 * d + 3) * b := Nat.mul_le_mul_left _ hb
      have g3 : 2 * 3 * b ≤ 2 * (2 * d + 3) * b := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_add] at g1
      omega
    · exact g
  obtain ⟨p, rfl⟩ : ∃ p, y = p + k := ⟨y - k, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, z = q + k := ⟨z - k, by omega⟩
  have e := crossings_pair d b p k q (by omega)
  have hn : b + p + k + k + q = b + (p + k) + (q + k) := by omega
  rw [← hn]
  refine ⟨(plan d (mult b p k k q)).drawing (b + p + k + k + q), ?_⟩
  generalize crossings ((plan d (mult b p k k q)).drawing (b + p + k + k + q)) = x at *
  generalize c d * (tri b + tri (p + k) + tri (q + k)) = u at *
  -- `x + 2 k b ≤ u + (2 d + 3) k²`
  have s1 : (d + 1) * (k * (2 * b)) ≤ (d + 1) * (k * (p + q)) + (d + 1) * (k * (2 * k)) := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have s3 : x + 2 * (k * b) ≤ u + (2 * d + 3) * (k * k) := by
    have r1 : (d + 1) * (k * (2 * b)) = 2 * d * (k * b) + 2 * (k * b) := by grind
    have r2 : (2 * d + 3) * (k * k) = (d + 1) * (k * (2 * k)) + k * k := by grind
    omega
  -- `(2 b - 2 s k)² ≤ s²` for `s = 2 d + 3`
  generalize 2 * d + 3 = s at *
  have s4 : 4 * (b * b) + 4 * (s * s * (k * k)) ≤ s * s + 8 * (s * (k * b)) := by
    have h1 : (0 : Int) ≤ (s - (2 * b - 2 * s * k)) * (s + (2 * b - 2 * s * k)) := by
      have e1 : 2 * s * (k + 1) = 2 * s * k + 2 * s := by grind
      have k2 : ((2 * s * k : Nat) : Int) ≤ (2 * b + s : Nat) := Int.ofNat_le.2 hk2
      have k3 : ((2 * b + s : Nat) : Int) < (2 * s * (k + 1) : Nat) := Int.ofNat_lt.2 hk3
      rw [e1] at k3
      push_cast at k2 k3
      exact Int.mul_nonneg (by omega) (by omega)
    have h2 : ((s : Int) - (2 * b - 2 * s * k)) * (s + (2 * b - 2 * s * k)) = (s * s + 8 * (s * (k * b)) : Nat) - (4 * (b * b) + 4 * (s * s * (k * k)) : Nat) := by push_cast; grind
    rw [h2] at h1
    omega
  have s5 : 4 * s * (x + 2 * (k * b)) ≤ 4 * s * (u + s * (k * k)) := Nat.mul_le_mul_left _ s3
  have r3 : 4 * s * (x + 2 * (k * b)) = 4 * s * x + 8 * (s * (k * b)) := by grind
  have r4 : 4 * s * (u + s * (k * k)) = 4 * s * u + 4 * (s * s * (k * k)) := by grind
  omega

/-- If `m ≥ 4` leaves the remainder 1 modulo 3, then the 3-page crossing number `c` of `K_{m,n}` satisfies
`c ≤ ⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋ - (n - 2)² / (6 m + 3) + (2 m + 1) / 12`. -/
theorem _root_.BookCrossing.crossing_number_one_mod_three_order (m n c : Nat) (hm : m % 3 = 1) (hm4 : 4 ≤ m) (h : IsBookCrossingNumber m n 3 c) :
    12 * (2 * m + 1) * c + 4 * ((n - 2) * (n - 2)) ≤ 12 * (2 * m + 1) * ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6)) + (2 * m + 1) * (2 * m + 1) := by
  rcases Nat.lt_or_ge n 3 with hn | hn
  · have e : (n - 2) * (n - 2) = 0 := by rw [(by omega : n - 2 = 0)]
    have h1 := Nat.mul_le_mul_left (12 * (2 * m + 1)) (Nat.le_trans (h.2 _) (Flag.drawing_crossings m n))
    omega
  obtain ⟨d, rfl⟩ : ∃ d, m = 3 * d + 4 := ⟨m / 3 - 1, by omega⟩
  have e6 : (3 * d + 4 - 1) * (3 * d + 4 - 2) / 6 = One.c d := by
    have h1 := c_eq d
    have e1 : 3 * d + 4 - 1 = 3 * (d + 1) := by omega
    have e2 : 3 * d + 4 - 2 = 3 * (d + 1) - 1 := by omega
    have : (3 * d + 4 - 1) * (3 * d + 4 - 2) = 6 * One.c d := by rw [e1, e2, Nat.mul_assoc, ← h1]; omega
    rw [this]; omega
  have e5 : 2 * (3 * d + 4) + 1 = 3 * (2 * d + 3) := by omega
  rw [e6, e5]
  obtain ⟨b, hb⟩ : ∃ b, b = n / 3 := ⟨_, rfl⟩
  have t0 := tri_two b
  have t1 := tri_two (b + 1)
  -- the three classes
  obtain ⟨y, z, hy, hz, hn3, hu⟩ : ∃ y z, b ≤ y ∧ b ≤ z ∧ n = b + y + z ∧ (n - 1) * (n - 2) / 6 = tri b + tri y + tri z := by
    obtain ⟨r, rfl⟩ : ∃ r, b = r + 1 := ⟨b - 1, by omega⟩
    have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hr with hr | hr | hr
    · refine ⟨r + 1, r + 1, by omega, by omega, by omega, ?_⟩
      have e1 : n - 1 = 3 * r + 2 := by omega
      have e2 : n - 2 = 3 * r + 1 := by omega
      have : (3 * r + 2) * (3 * r + 1) = 18 * tri (r + 1) + 2 := by generalize tri (r + 1) = s at *; grind
      rw [e1, e2, this]; omega
    · refine ⟨r + 1 + 1, r + 1, by omega, by omega, by omega, ?_⟩
      have e1 : n - 1 = 3 * r + 3 := by omega
      have e2 : n - 2 = 3 * r + 2 := by omega
      have : (3 * r + 3) * (3 * r + 2) = 12 * tri (r + 1) + 6 * tri (r + 1 + 1) := by generalize tri (r + 1) = s at *; generalize tri (r + 1 + 1) = s' at *; grind
      rw [e1, e2, this]; omega
    · refine ⟨r + 1 + 1, r + 1 + 1, by omega, by omega, by omega, ?_⟩
      have e1 : n - 1 = 3 * r + 4 := by omega
      have e2 : n - 2 = 3 * r + 3 := by omega
      have : (3 * r + 4) * (3 * r + 3) = 6 * tri (r + 1) + 12 * tri (r + 1 + 1) := by generalize tri (r + 1) = s at *; generalize tri (r + 1 + 1) = s' at *; grind
      rw [e1, e2, this]; omega
  obtain ⟨D, hD⟩ := saving d b y z hy hz (by omega)
  subst hn3
  have h1 := Nat.mul_le_mul_left (4 * (2 * d + 3)) (h.2 D)
  have h2 : (b + y + z - 2) * (b + y + z - 2) ≤ 3 * b * (3 * b) := Nat.mul_le_mul (by omega) (by omega)
  have h3 : 3 * b * (3 * b) = 9 * (b * b) := by grind
  rw [hu]
  generalize One.c d * (tri b + tri y + tri z) = u at *
  have r1 : 12 * (3 * (2 * d + 3)) * c = 9 * (4 * (2 * d + 3) * c) := by grind
  have r2 : 12 * (3 * (2 * d + 3)) * u = 9 * (4 * (2 * d + 3) * u) := by grind
  have r3 : 3 * (2 * d + 3) * (3 * (2 * d + 3)) = 9 * ((2 * d + 3) * (2 * d + 3)) := by grind
  rw [r1, r2, r3]
  omega
end BookCrossing.One
