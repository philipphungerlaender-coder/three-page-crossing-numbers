import BookCrossing.Sharp.Sizes
import BookCrossing.Sharp.Upper
import BookCrossing.Full.Exact
/-!
# The 3-page crossing number of `K_{m,n}` for all large `m ≤ n` with `n` a little smaller than `2 m`

Let `U = ⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋` be the number of crossings of the construction by de Klerk, Pasechnik and Salazar. The crossing number is `U - gain m n`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- how much better than the construction the best drawings of `K_{m,n}` are, for `m ≤ n` -/
def gain (m n : Nat) : Nat :=
  if m % 3 = 1 then
    if n % 3 = 1 then max (n / 3) (2 * (n / 3) - m / 3 - 1)
    else if n % 3 = 2 then 2 * (n / 3) - 1
    else 2 * (n / 3 - m / 3) - 1
  else if m % 3 = 2 ∧ n % 3 = 1 then 2 * (m / 3) - 1
  else 0

/-- The remaining case: both `m` and `n` leave the remainder 1 modulo 3, and two vertices are missing in the same group of exactly one part. -/
def OneSmall : Prop := ∀ K : Nat, 1 ≤ K → ∃ N L0 : Nat, ∀ (m n L a b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat), NearAny L a b D sb sa → L0 ≤ L → N ≤ a → N ≤ b →
  K * b + a ≤ 2 * (K * a) → K * a + b ≤ 2 * (K * b) → m + 2 = 3 * a → n + 2 = 3 * b → excess (ga sa) a = 0 → excess (gb sb) b = 0 → MM D sb sa ≤ 2000000 → (∀ q p, IV D sb sa q p = false) →
  ((∃ j, j < 3 ∧ dev (gb sb) b j = -2) ∧ (∀ i, i < 3 → -1 ≤ dev (ga sa) a i)) ∨ ((∃ i, i < 3 ∧ dev (ga sa) a i = -2) ∧ ∀ j, j < 3 → -1 ≤ dev (gb sb) b j) →
  ∀ g : Int, a - 1 ≤ g → b - 1 ≤ g → 2 * a - b - 2 ≤ g → 2 * b - a - 2 ≤ g → tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D + 4 * g

/-- from the number of crossings with `tri` to the number of crossings of the construction -/
theorem from_tri {m n a b c g : Nat} (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 2) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (m1 : 1 ≤ m) (n1 : 1 ≤ n) (h : tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (c : Int) + 4 * (g : Int)) :
    (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ c + g := by
  have u := floor_any hm hm2 m1
  have v := floor_any hn hn2 n1
  generalize (m - 1) * (m - 2) / 6 = P at u ⊢
  generalize (n - 1) * (n - 2) / 6 = Q at v ⊢
  have q := Int.mul_le_mul u v (by omega) (Int.le_trans (by omega) u)
  have q2 : (2 * P * (2 * Q) : Int) = 4 * (P * Q) := by grind
  have q3 : (P * Q : Int) ≤ c + g := by omega
  exact_mod_cast q3
/-- the ratio of the numbers of vertices and the ratio of the sizes of the groups -/
theorem ratio_groups {K m n : Nat} (hK : 1 ≤ K) (h : K * n + m ≤ 2 * (K * m)) (hm : K * (2 * K + 2) ≤ m) : (K + 1) * ((n + 2) / 3) + (m + 2) / 3 ≤ 2 * ((K + 1) * ((m + 2) / 3)) := by
  have q : n + (2 * K + 2) ≤ 2 * m := Nat.le_of_mul_le_mul_left (by rw [Nat.mul_add, Nat.mul_left_comm K 2 m]; omega : K * (n + (2 * K + 2)) ≤ K * (2 * m)) hK
  have p1 := Nat.mul_le_mul_left K (by omega : m ≤ 3 * ((m + 2) / 3))
  have p2 := Nat.mul_le_mul_left K (by omega : 3 * ((n + 2) / 3) ≤ n + 2)
  rw [Nat.mul_left_comm] at p1 p2
  rw [Nat.mul_add] at p2
  rw [Nat.add_mul, Nat.add_mul]
  omega

/-- **The lower bound** for `m ≤ n ≤ (2 - 1 / K) m`. -/
theorem lower_exact (one : OneSmall) (K : Nat) : ∃ N : Nat, ∀ m n : Nat, N ≤ m → m ≤ n → K * n + m ≤ 2 * (K * m) → ∀ D : BookDrawing m n 3,
    (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ crossings D + gain m n := by
  obtain ⟨N0, h0⟩ := lower_bound_full
  obtain ⟨N1, L1, h1⟩ := one (K + 1) (by omega)
  obtain ⟨N2, h2⟩ := sized (K + 1) (by omega)
  obtain ⟨N3, h3⟩ := optimal_near (1000000 * (K + 1) + L1)
  refine ⟨N0 + 3 * N1 + 3 * N2 + N3 + K * (2 * K + 2) + 3000000000000000000000, fun m n hm hmn r D => ?_⟩
  have K1 : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with z | z
    · subst z; omega
    · exact z
  have r' : K * m + n ≤ 2 * (K * n) := by
    have := Nat.mul_le_mul_left K hmn
    have := Nat.mul_le_mul_right n K1
    omega
  have ra := ratio_groups K1 r (by omega)
  have rb := ratio_groups K1 r' (by omega)
  by_cases e1 : m % 3 = 1
  · by_cases e2 : n % 3 = 1
    · -- both remainders are 1
      obtain ⟨D', sb, sa, hD, hN⟩ := h3 m n (by omega) (by omega)
      obtain ⟨s, z⟩ := h2 (1000000 * (K + 1) + L1) ((m + 2) / 3) ((n + 2) / 3) (by omega) (by omega) (by omega) ra rb
      have g : gain m n = max (n / 3) (2 * (n / 3) - m / 3 - 1) := by unfold gain; rw [ite_eq_left e1, ite_eq_left e2]
      have g1 : n / 3 ≤ gain m n := by rw [g]; exact Nat.le_max_left _ _
      have g2 : 2 * (n / 3) - m / 3 - 1 ≤ gain m n := by rw [g]; exact Nat.le_max_right _ _
      have k := hN.low_both z (by omega) (by omega) (by omega) (g := gain m n) (by rw [KC_val]; omega) fun hX hY hM hI c =>
        h1 m n _ _ _ D' sb sa hN (by omega) (by omega) (by omega) ra rb (by omega) (by omega) hX hY hM hI c _ (by omega) (by omega) (by omega) (by omega)
      exact Nat.le_trans (from_tri (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) k) (Nat.add_le_add_right (hD D) _)
    · -- the first remainder is 1
      obtain ⟨D', sb, sa, hD, hN⟩ := h3 n m (by omega) (by omega)
      obtain ⟨s, z⟩ := h2 (1000000 * (K + 1) + L1) ((n + 2) / 3) ((m + 2) / 3) (by omega) (by omega) (by omega) rb ra
      have g : gain m n = if n % 3 = 2 then 2 * (n / 3) - 1 else 2 * (n / 3 - m / 3) - 1 := by unfold gain; rw [ite_eq_left e1, ite_eq_right e2]
      have k := hN.low_two z (by omega) (by omega) (by omega) (by omega) (g := gain m n) (by omega) (by rw [g]; split <;> omega) (by rw [g]; split <;> omega)
      have k2 := from_tri (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) k
      have k3 := hD (other D)
      rw [crossings_other] at k3
      rw [Nat.mul_comm]
      exact Nat.le_trans k2 (Nat.add_le_add_right k3 _)
  · by_cases e2 : n % 3 = 1
    · -- the second remainder is 1
      obtain ⟨D', sb, sa, hD, hN⟩ := h3 m n (by omega) (by omega)
      obtain ⟨s, z⟩ := h2 (1000000 * (K + 1) + L1) ((m + 2) / 3) ((n + 2) / 3) (by omega) (by omega) (by omega) ra rb
      have g : gain m n = if m % 3 = 2 then 2 * (m / 3) - 1 else 0 := by
        unfold gain; rw [ite_eq_right e1]
        by_cases e3 : m % 3 = 2
        · rw [ite_eq_left ⟨e3, e2⟩, ite_eq_left e3]
        · rw [ite_eq_right (fun h => e3 h.1), ite_eq_right e3]
      have k := hN.low_two z (by omega) (by omega) (by omega) (by omega) (g := gain m n) (by omega) (by rw [g]; split <;> omega) (by rw [g]; split <;> omega)
      exact Nat.le_trans (from_tri (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) k) (Nat.add_le_add_right (hD D) _)
    · exact Nat.le_trans (h0 m n (by omega) (by omega) e1 (Or.inl e2) D) (Nat.le_add_right _ _)

/-- **The upper bound** for all `4 ≤ m ≤ n`. -/
theorem upper_exact {m n c : Nat} (hm : 4 ≤ m) (hmn : m ≤ n) (h : IsBookCrossingNumber m n 3 c) : c + gain m n ≤ (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  by_cases e1 : m % 3 = 1
  · have k := crossing_number_one_mod_three_lt m n c e1 hm (by omega) (by omega) h
    by_cases e2 : n % 3 = 1
    · have k2 := crossing_number_both_one m n c e1 e2 hm (by omega) (by omega) h
      rw [ite_eq_left e2] at k
      have g : gain m n = max (n / 3) (2 * (n / 3) - m / 3 - 1) := by unfold gain; rw [ite_eq_left e1, ite_eq_left e2]
      rw [g]
      rcases Nat.le_total (n / 3) (2 * (n / 3) - m / 3 - 1) with q | q
      · rw [Nat.max_eq_right q]; exact k2
      · rw [Nat.max_eq_left q]; exact k
    · have g : gain m n = if n % 3 = 2 then 2 * (n / 3) - 1 else 2 * (n / 3 - m / 3) - 1 := by unfold gain; rw [ite_eq_left e1, ite_eq_right e2]
      rw [ite_eq_right e2] at k
      rw [g]; exact k
  · by_cases e2 : m % 3 = 2 ∧ n % 3 = 1
    · have k := crossing_number_one_mod_three_lt n m c e2.2 (by omega) hm (by omega) (swap_number h)
      have g : gain m n = 2 * (m / 3) - 1 := by unfold gain; rw [ite_eq_right e1, ite_eq_left e2]
      rw [ite_eq_right e1, ite_eq_left e2.1, Nat.mul_comm ((n - 1) * (n - 2) / 6)] at k
      rw [g]; exact k
    · have g : gain m n = 0 := by unfold gain; rw [ite_eq_right e1, ite_eq_right e2]
      rw [g]; exact Nat.le_trans (h.2 _) (drawing_crossings m n)

/-- **The exact values**: for all sufficiently large `m ≤ n` with `n ≤ (2 - 1 / K) m`, the 3-page crossing number of `K_{m,n}` is `U - gain m n`. -/
theorem exact_values_of (one : OneSmall) (K : Nat) : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → m ≤ n → K * n + m ≤ 2 * (K * m) → IsBookCrossingNumber m n 3 c →
    c + gain m n = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨N, h⟩ := lower_exact one K
  refine ⟨N + 4, fun m n c hm hmn r hc => Nat.le_antisymm (upper_exact (by omega) hmn hc) ?_⟩
  obtain ⟨⟨D, hD⟩, _⟩ := hc
  rw [← hD]
  exact h m n (by omega) hmn r D
end BookCrossing.Stable
