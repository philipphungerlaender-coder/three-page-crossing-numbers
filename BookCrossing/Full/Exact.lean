import BookCrossing.Full.Final
import BookCrossing.Any.Exact
import BookCrossing.One.Main
/-!
# For which large `m` and `n` is the construction optimal?

Let `U = ⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋` be the number of crossings of the construction by de Klerk, Pasechnik and Salazar.
For all sufficiently large `m` and `n`, the 3-page crossing number of `K_{m,n}` is `U` if and only if

* neither `m` nor `n` leaves the remainder 1 modulo 3, or
* exactly one of them leaves the remainder 1, and the other one is divisible by 3 and smaller.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Flag

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- A drawing close to the normal drawing has at least as many crossings as the construction. -/
theorem NearAny.full (h : NearAny L a b D sb sa) (hL : 1000000 ≤ L) (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 2) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (ha : 1000 ≤ a) (hb : 1000 ≤ b)
    (h3 : m % 3 ≠ 1) (h4 : n % 3 ≠ 1 ∨ (m % 3 = 0 ∧ m < n)) :
    (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ crossings D := by
  have k := h.bound hL hm hn ha hb (by omega)
  have u := floor_any hm hm2 (by omega)
  have v := floor_any hn hn2 (by omega)
  generalize (m - 1) * (m - 2) / 6 = P at u ⊢
  generalize (n - 1) * (n - 2) / 6 = Q at v ⊢
  have q := Int.mul_le_mul u v (by omega) (Int.le_trans (by omega) u)
  have q2 : (2 * P * (2 * Q) : Int) = 4 * (P * Q) := by grind
  have q3 : (P * Q : Int) ≤ crossings D := by omega
  exact_mod_cast q3
end

theorem swap_number {m n c : Nat} (h : IsBookCrossingNumber m n 3 c) : IsBookCrossingNumber n m 3 c := by
  obtain ⟨⟨D, hD⟩, hmin⟩ := h
  exact ⟨⟨other D, by rw [crossings_other]; exact hD⟩, fun D' => by rw [← crossings_other]; exact hmin _⟩

/-- **The lower bound**: no drawing has fewer crossings than the construction. -/
theorem lower_bound_full : ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → m % 3 ≠ 1 → n % 3 ≠ 1 ∨ (m % 3 = 0 ∧ m < n) → ∀ D : BookDrawing m n 3,
    (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ crossings D := by
  obtain ⟨N, h⟩ := optimal_near 1000000
  refine ⟨N + 3000, fun m n hm hn h3 h4 D' => ?_⟩
  obtain ⟨D, sb, sa, hD, hN⟩ := h m n (by omega) (by omega)
  exact Nat.le_trans (hN.full (Nat.le_refl _) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h3 h4) (hD D')

/-- **The complete answer for large `m` and `n`**: the construction is optimal if and only if neither `m` nor `n` leaves the remainder 1 modulo 3,
or exactly one of them leaves the remainder 1 and the other one is divisible by 3 and smaller. -/
theorem optimal_iff : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → N ≤ n → IsBookCrossingNumber m n 3 c →
    (c = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ↔ (m % 3 ≠ 1 ∧ n % 3 ≠ 1) ∨ (m % 3 = 1 ∧ n % 3 = 0 ∧ n < m) ∨ (n % 3 = 1 ∧ m % 3 = 0 ∧ m < n)) := by
  obtain ⟨N, low⟩ := lower_bound_full
  refine ⟨N + 10, fun m n c hm hn h => ⟨fun e => ?_, fun e => Nat.le_antisymm (Nat.le_trans (h.2 _) (drawing_crossings m n)) ?_⟩⟩
  · -- otherwise there is a better drawing
    have a1 : m % 3 = 1 → ¬(n % 3 ≠ 0 ∨ m < n) := fun g1 g2 => by
      have k := crossing_number_one_mod_three_lt m n c g1 (by omega) (by omega) g2 h
      rw [← e] at k
      have : 0 < (if n % 3 = 1 then n / 3 else if n % 3 = 2 then 2 * (n / 3) - 1 else 2 * (n / 3 - m / 3) - 1) := by
        split
        · omega
        · split <;> omega
      omega
    have a2 : n % 3 = 1 → ¬(m % 3 ≠ 0 ∨ n < m) := fun g1 g2 => by
      have k := crossing_number_one_mod_three_lt n m c g1 (by omega) (by omega) g2 (swap_number h)
      rw [Nat.mul_comm ((n - 1) * (n - 2) / 6), ← e] at k
      have : 0 < (if m % 3 = 1 then m / 3 else if m % 3 = 2 then 2 * (m / 3) - 1 else 2 * (m / 3 - n / 3) - 1) := by
        split
        · omega
        · split <;> omega
      omega
    by_cases g1 : m % 3 = 1
    · have := a1 g1; omega
    · by_cases g2 : n % 3 = 1
      · have := a2 g2; omega
      · exact Or.inl ⟨g1, g2⟩
  · obtain ⟨⟨D, hD⟩, _⟩ := h
    rw [← hD]
    rcases e with e | e | e
    · exact low m n (by omega) (by omega) e.1 (Or.inl e.2) D
    · have k := low n m (by omega) (by omega) (by omega) (Or.inr e.2) (other D)
      rw [crossings_other, Nat.mul_comm] at k; exact k
    · exact low m n (by omega) (by omega) (by omega) (Or.inr e.2) D
end BookCrossing.Stable
