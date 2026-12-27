import BookCrossing.Ratio.Final
import BookCrossing.Quad.Sizes
/-!
# What further wrong edges save at a corner, for groups of any sizes

`kappa e k` is the number for a corner with `k` wrong edges to one vertex, if the sizes of the two groups at this corner differ by `e`. For `e ≤ 1` it is the number `bonus e k`.
-/
namespace BookCrossing.Ratio
open BookCrossing BookCrossing.Num

/-- `k (k - 1) / 2` for `e = 0`, and `⌊(k - e) ^ 2 / 4⌋` for `1 ≤ e ≤ k` -/
def kappa (e k : Nat) : Nat := if e = 0 then k * (k - 1) / 2 else (k - e) * (k - e) / 4

theorem kappa_zero (k : Nat) : kappa 0 k = bonus 0 k := rfl
theorem kappa_one (k : Nat) : kappa 1 k = bonus 1 k := rfl
theorem kappa_pos {e : Nat} (h : 1 ≤ e) (k : Nat) : kappa e k = (k - e) * (k - e) / 4 := by unfold kappa; rw [ite_eq_right (by omega)]
/-- larger differences of the sizes save less -/
theorem kappa_anti {e k : Nat} (h : 1 ≤ e) : kappa e k ≤ bonus 1 k := by
  rw [kappa_pos h]
  exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
theorem kappa_half (e k : Nat) : 2 * kappa e k ≤ k * k := by
  rcases Nat.eq_zero_or_pos e with rfl | h
  · have := Nat.mul_le_mul_left k (Nat.sub_le k 1)
    show 2 * (k * (k - 1) / 2) ≤ _
    omega
  · have := Nat.mul_le_mul (Nat.sub_le k e) (Nat.sub_le k e)
    rw [kappa_pos h]
    omega
/-- what `N` cells save at a corner with `k` wrong edges -/
theorem kappa_ge {θ ω : Int} {e k : Nat} (h : (θ = 0 ∧ ω = 1 ∧ e = 0) ∨ (θ = 1 ∧ ω = 2 * e ∧ 1 ≤ e)) {N : Int} (hN : 0 ≤ N) : 4 * ((k : Int) * N) ≤ 2 * ((1 + θ) * (N * N) + ω * N) + 4 * (kappa e k : Nat) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, h⟩
  · have h1 : 2 * kappa 0 k + k = k * k := by
      show 2 * (k * (k - 1) / 2) + k = _
      rcases k with _ | j
      · rfl
      · rw [Nat.add_sub_cancel]
        have h1 : (j + 1) * j % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one j with g | g
          · rw [Nat.mul_mod, g, Nat.mul_zero]
          · rw [Nat.mul_mod, Nat.add_mod, g]
        have h2 : (j + 1) * (j + 1) = (j + 1) * j + (j + 1) := Nat.mul_add_one _ _
        omega
    have h2 : 2 * (kappa 0 k : Int) + k = k * k := by exact_mod_cast h1
    have h3 := Stable.mul_succ_nonneg (N - k)
    grind
  · rw [kappa_pos h]
    by_cases g : e ≤ k
    · obtain ⟨x, rfl⟩ : ∃ x, k = e + x := ⟨k - e, by omega⟩
      rw [Nat.add_sub_cancel_left]
      have h2 : (x : Int) * x - 1 ≤ 4 * ((x * x / 4 : Nat) : Int) ∧ ((x : Int) % 2 = 0 → (x : Int) * x ≤ 4 * ((x * x / 4 : Nat) : Int)) := by
        obtain ⟨q, hq⟩ : ∃ q, x = 2 * q ∨ x = 2 * q + 1 := ⟨x / 2, by omega⟩
        rcases hq with rfl | rfl
        · have e1 : 2 * q * (2 * q) = 4 * (q * q) := by grind
          rw [e1, Nat.mul_div_cancel_left _ (by decide)]
          have e2 : ((2 * q : Nat) : Int) * ((2 * q : Nat) : Int) = 4 * ((q * q : Nat) : Int) := by push_cast; grind
          rw [e2]; omega
        · have e1 : (2 * q + 1) * (2 * q + 1) = 4 * (q * q + q) + 1 := by grind
          rw [e1, show (4 * (q * q + q) + 1) / 4 = q * q + q by omega]
          have e2 : ((2 * q + 1 : Nat) : Int) * ((2 * q + 1 : Nat) : Int) = 4 * ((q * q + q : Nat) : Int) + 1 := by push_cast; grind
          rw [e2]
          exact ⟨by omega, fun h => by omega⟩
      generalize ((x * x / 4 : Nat) : Int) = B at *
      push_cast
      have key : 4 * ((x : Int) * N) ≤ 4 * (N * N) + 4 * B := by
        rcases (by omega : (x : Int) % 2 = 0 ∨ (x : Int) % 2 = 1) with f | f
        · have h3 := mul_self_nonneg ((x : Int) - 2 * N)
          have := h2.2 f
          grind
        · have h3 : 1 ≤ ((x : Int) - 2 * N) * (x - 2 * N) := by
            have h4 : (x : Int) - 2 * N ≤ -1 ∨ 1 ≤ (x : Int) - 2 * N := by omega
            rcases h4 with h4 | h4
            · have := Int.mul_le_mul (by omega : 1 ≤ -((x : Int) - 2 * N)) (by omega : 1 ≤ -((x : Int) - 2 * N)) (by decide) (by omega)
              grind
            · have := Int.mul_le_mul h4 h4 (by decide) (by omega)
              omega
          have := h2.1
          grind
      grind
    · rw [show k - e = 0 by omega]
      have h1 := Int.mul_nonneg (by omega : (0 : Int) ≤ e - k) hN
      have h2 := mul_self_nonneg N
      have e1 : ((e : Int) - k) * N = e * N - k * N := Int.sub_mul _ _ _
      simp only [Nat.zero_mul, Nat.zero_div, Int.natCast_zero, Int.mul_zero, Int.add_zero]
      grind
end BookCrossing.Ratio
