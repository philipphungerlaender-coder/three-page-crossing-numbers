import BookCrossing.Any.Exact
import BookCrossing.One.Main
import BookCrossing.Value.Lower
/-!
# The exact value if `m` leaves the remainder 1 and `n` does not
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Flag

/-- the bounds for `a` and `b` that we need -/
theorem large_enough (k : Nat) : ∃ N : Nat, ∀ a : Nat, N ≤ a → 1000000000 * (k * k) ≤ a ∧ (k : Int) * (6 * (200000 * k) + 28 * (200000 * k * (200000 * k) * (200000 * k))) ≤ a := by
  refine ⟨1000000000 * (k * k) + ((k : Int) * (6 * (200000 * k) + 28 * (200000 * k * (200000 * k) * (200000 * k)))).toNat, fun a ha => ?_⟩
  generalize (k : Int) * (6 * (200000 * k) + 28 * (200000 * k * (200000 * k) * (200000 * k))) = X at *
  omega

/-- **The exact value for `m % 3 = 1` and `n % 3 ≠ 1`**, if `m / n` is bounded and `n` is a little smaller than `2 m`. -/
theorem exact_one (K : Nat) : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → N ≤ n → K * n + m ≤ 2 * K * m → m ≤ K * n → m % 3 = 1 → n % 3 ≠ 1 →
    IsBookCrossingNumber m n 3 c → c + gain1 m n = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨N1, h1⟩ := optimal_near (1000000 * (K + 1))
  obtain ⟨N2, h2⟩ := large_enough (K + 1)
  refine ⟨N1 + 3 * N2 + 10, fun m n c hm hn r1 r2 h3 h4 hc => Nat.le_antisymm ?_ ?_⟩
  · -- the upper bound
    by_cases g : n % 3 ≠ 0 ∨ m < n
    · have u := crossing_number_one_mod_three_lt m n c h3 (by omega) (by omega) g hc
      unfold gain1
      rw [ite_eq_right h4] at u ⊢
      by_cases e : n % 3 = 2
      · rw [ite_eq_left e] at u ⊢; exact u
      · rw [ite_eq_right e] at u ⊢
        have : 2 * (n / 3) - 2 * (m / 3) - 1 = 2 * (n / 3 - m / 3) - 1 := by omega
        rw [this]; exact u
    · have u := hc.2 (drawing m n)
      have v := drawing_crossings m n
      have : gain1 m n = 0 := by
        unfold gain1
        rw [ite_eq_right h4, ite_eq_right (by omega : ¬ n % 3 = 2)]; omega
      omega
  · -- the lower bound
    obtain ⟨D, sb, sa, hD, hN⟩ := h1 m n (by omega) (by omega)
    obtain ⟨⟨D', hD'⟩, hmin⟩ := hc
    have e : crossings D = c := Nat.le_antisymm (by rw [← hD']; exact hD D') (hmin D)
    have ha := h2 ((m + 2) / 3) (by omega)
    have hb := h2 ((n + 2) / 3) (by omega)
    have r1' : K * n + m ≤ 2 * (K * m) := by rw [← Nat.mul_assoc]; exact r1
    have a1 : 3 * (K * ((m + 2) / 3)) = K * (m + 2) := by rw [Nat.mul_left_comm, (by omega : 3 * ((m + 2) / 3) = m + 2)]
    have b1 : 3 * (K * ((n + 2) / 3)) ≤ K * (n + 2) := by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left K (by omega)
    have b2 : K * n ≤ 3 * (K * ((n + 2) / 3)) := by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left K (by omega)
    rw [Nat.mul_add] at a1 b1
    have K1 : 1 ≤ K := by
      rcases Nat.eq_zero_or_pos K with z | z
      · subst z; omega
      · exact z
    have r3 : (((m + 2) / 3 : Nat) : Int) ≤ ((K + 1 : Nat) : Int) * (2 * ((m + 2) / 3 : Nat) - ((n + 2) / 3 : Nat)) := by
      generalize hx : (m + 2) / 3 = x at *
      generalize hy : (n + 2) / 3 = y at *
      have e1 : ((K + 1 : Nat) : Int) * (2 * (x : Nat) - (y : Nat)) = 2 * ((K * x : Nat) : Int) - ((K * y : Nat) : Int) + (2 * x - y) := by
        rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul]; grind
      have xy : y ≤ 2 * x := by
        have h5 : K * n ≤ K * (2 * m) := by rw [Nat.mul_left_comm]; omega
        have := Nat.le_of_mul_le_mul_left h5 K1
        omega
      rw [e1]; omega
    have r4 : (m + 2) / 3 ≤ (K + 1) * ((n + 2) / 3) := by rw [Nat.add_mul, Nat.one_mul]; omega
    have key := hN.gain_one (k := K + 1) (by omega) (Nat.le_refl _) (by omega) (by omega) (by omega) r3 r4 ha.1 hb.1 rfl ha.2 hb.2 (Nat.le_trans (hD _) (drawing_crossings m n))
    rw [e] at key; exact key
end BookCrossing.Stable
