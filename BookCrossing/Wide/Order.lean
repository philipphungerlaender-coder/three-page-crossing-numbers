import BookCrossing.One.Order
import BookCrossing.Wide.Main
/-!
# The difference to the construction if `n` is much larger than `m`

`crossing_number_lower_wide`: `U - (1/6 + 1/(6 T)) n² / m` is a lower bound for all large `m` and all `n ≥ K m`.
`crossing_number_one_mod_three_wide`: If `m` leaves the remainder 1 modulo 3, then the difference is between `(1/6 - 1/(6 T)) n² / m` and `(1/6 + 1/(6 T)) n² / m`.
-/
namespace BookCrossing
open BookCrossing.Num

theorem crossing_number_lower_wide (T : Nat) (hT : 1 ≤ T) : ∃ N K : Nat, ∀ m n c : Nat, N ≤ m → K * m ≤ n → IsBookCrossingNumber m n 3 c →
    6 * T * m * ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6)) ≤ 6 * T * m * c + (T + 1) * (n * n) := by
  obtain ⟨N, K, h⟩ := Stable.lower_bound_wide T hT
  refine ⟨N, K, fun m n c hm hn hc => ?_⟩
  obtain ⟨D, hD⟩ := hc.1
  have := h m n hm hn D
  rw [hD] at this
  rw [Nat.mul_comm (6 * T * m), Nat.mul_comm (6 * T * m)]
  exact this

theorem crossing_number_one_mod_three_wide (T : Nat) (hT : 1 ≤ T) : ∃ N K : Nat, ∀ m n c : Nat, N ≤ m → K * m ≤ n → m % 3 = 1 → IsBookCrossingNumber m n 3 c →
    6 * T * m * c + (T - 1) * (n * n) ≤ 6 * T * m * ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6)) ∧
    6 * T * m * ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6)) ≤ 6 * T * m * c + (T + 1) * (n * n) := by
  obtain ⟨N, K, h⟩ := crossing_number_lower_wide T hT
  refine ⟨N + T + 4, K + 16 * T, fun m n c hm hn e hc => ?_⟩
  rw [Nat.add_mul] at hn
  refine ⟨?_, h m n c (by omega) (by omega) hc⟩
  have k := crossing_number_one_mod_three_order m n c e (by omega) hc
  generalize (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) = u at *
  have h1 : 16 * (T * m) ≤ n := by rw [← Nat.mul_assoc]; omega
  have h2 : m ≤ T * m := Nat.le_mul_of_pos_left _ hT
  have h3 : T ≤ T * m := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel] at k ⊢
  have k1 : (12 * (2 * m + 1) * c + 4 * (p * p) : Int) ≤ 12 * (2 * m + 1) * u + (2 * m + 1) * (2 * m + 1) := by exact_mod_cast k
  have g1 : (16 * (((t : Int) + 1) * m)) ≤ p + 2 := by exact_mod_cast h1
  have g2 : (m : Int) ≤ (t + 1) * m := by exact_mod_cast h2
  have g3 : (t + 1 : Int) ≤ (t + 1) * m := by exact_mod_cast h3
  have g4 : (t : Int) + 5 ≤ m := by omega
  suffices H : (6 * ((t : Int) + 1) * m * c + t * ((p + 2) * (p + 2))) ≤ 6 * (t + 1) * m * u by exact_mod_cast H
  have q1 : ((t : Int) + 1) * m * (12 * (2 * m + 1) * c) + (t + 1) * m * (4 * (p * p)) ≤ (t + 1) * m * (12 * (2 * m + 1) * u) + (t + 1) * m * ((2 * m + 1) * (2 * m + 1)) := by
    rw [← Int.mul_add, ← Int.mul_add]
    exact Int.mul_le_mul_of_nonneg_left k1 (Int.mul_nonneg (by omega) (Int.natCast_nonneg m))
  -- the main estimate
  have q2 : (4 * (m : Int) + 2) * (t * ((p + 2) * (p + 2))) + (t + 1) * m * ((2 * m + 1) * (2 * m + 1)) ≤ (t + 1) * m * (4 * (p * p)) := by
    generalize hP : ((t : Int) + 1) * m = P at *
    have a1 := Int.mul_le_mul_of_nonneg_right g1 (by omega : 0 ≤ (p : Int) + 2)
    have a2 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul g1 g1 (by omega) (by omega)) (Int.natCast_nonneg m)
    have a3 := Int.mul_le_mul_of_nonneg_left g2 (Int.mul_nonneg (by omega : 0 ≤ P) (Int.natCast_nonneg m))
    have a4 := Int.mul_nonneg (mul_self_nonneg ((p : Int) + 2)) (by omega : 0 ≤ (m : Int) - (t + 1))
    have a5 := Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ P) (Int.natCast_nonneg m)) (by omega : 0 ≤ (m : Int) - 5)
    have a6 := Int.mul_nonneg (by omega : 0 ≤ P) (by omega : 0 ≤ (m : Int) - 5)
    have a7 := mul_self_nonneg ((p : Int) + 2)
    have a8 := Int.mul_nonneg a7 (Int.natCast_nonneg m)
    have e : (4 * (m : Int) + 2) * (t * ((p + 2) * (p + 2))) = 4 * (P * ((p + 2) * (p + 2))) - (4 * m - 2 * t) * ((p + 2) * (p + 2)) := by rw [← hP]; grind
    rw [e]
    grind
  have e1 : (4 * (m : Int) + 2) * (6 * (t + 1) * m * c + t * ((p + 2) * (p + 2))) = (t + 1) * m * (12 * (2 * m + 1) * c) + (4 * (m : Int) + 2) * (t * ((p + 2) * (p + 2))) := by grind
  have e2 : (4 * (m : Int) + 2) * (6 * (t + 1) * m * u) = (t + 1) * m * (12 * (2 * m + 1) * u) := by grind
  refine Int.le_of_mul_le_mul_left (a := 4 * (m : Int) + 2) ?_ (by omega)
  rw [e1, e2]
  omega
end BookCrossing
