import BookCrossing.Optimal.Exists
import BookCrossing.Exact.Low
import BookCrossing.Exact.Upper
import BookCrossing.Exact.Zero
/-!
# The 3-page crossing number of `K_{m,n}` for large `m` and `n`

Let `U = ⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋` be the number of crossings of the construction by de Klerk, Pasechnik and Salazar.

* `exact_values_best`: The crossing number is `U - gain m n` for all large `m ≤ n`. A condition on `n / m` is only needed if `m` leaves the remainder 1 modulo 3.
* `optimal_iff`: for which large `m` and `n` the construction is optimal
* `upper_exact`: the upper bound, for all `4 ≤ m ≤ n`
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- **Neither number leaves the remainder 1.** -/
theorem Close.low_zero (h : Close L a b D sb sa) (hL : 1000000 ≤ L) (hab : a ≤ b) (ha : 1000000000000000000000 ≤ a) (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 1) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 1) :
    tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D := by
  by_cases hc : 4 * (crossings D : Int) ≤ tri a (3 * a - m) * tri b (3 * b - n)
  · obtain ⟨h, hX, hY, hM, hI⟩ := h.coarse_wide hL hm hm2 hn (by omega) hab (by omega) hc
    obtain ⟨s, s0, s1, s2, s3⟩ := influence (Nat.le_refl 1) hL a
    obtain ⟨s', s0', s1', s2', s3'⟩ := influence (Nat.le_refl 1) hL b
    refine h.zero hm hm2 hn2 (by omega) (by omega) hX hY hM hI (μ := a) (Int.le_refl _) (by rw [KC_val]; omega)
      (h.GL_ge (by omega) (by omega) (by omega) (by omega) (by omega) hX hY (s := s) (s' := s') (by omega) (by omega) s1 s1' (by omega) (by omega) (by omega) (by omega) (by omega))
      (h.GR_ge (by omega) (by omega) (by omega) (by omega) (by omega) hX hY (s := s) (s' := s') (by omega) (by omega) s1 s1' (by omega) (by omega) (by omega) (by omega) (by omega))
  · omega

/-- **Only the second number leaves the remainder 1.** The bound for the quotient is no condition if `a ≤ b`. -/
theorem Close.low_two (h : Close L a b D sb sa) {K : Nat} (hK : 1 ≤ K) (hL : 1000000 * K ≤ L) (ha : 1000000000000000000000 ≤ a) (hb : 2 * (K * (384000112000000000008 + 108)) ≤ b)
    (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 1) (hn : n + 2 = 3 * b) (r3 : K * a + b ≤ 3 * (K * b)) (r2 : 3 * a = m + 1 → K * a + b ≤ 2 * (K * b))
    {g : Int} (hg : 0 ≤ g) (g0 : 2 * (a : Int) - 2 * b + 1 ≤ g) (g1 : 3 * a = m + 1 → 2 * (a : Int) - 3 ≤ g) : tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D + 4 * g := by
  have k0 : (384000112000000000008 + 108) ≤ K * (384000112000000000008 + 108) := Nat.le_mul_of_pos_left _ hK
  have ab : a ≤ 3 * b := Nat.le_of_mul_le_mul_left (by rw [Nat.mul_left_comm]; omega : K * a ≤ K * (3 * b)) hK
  by_cases hc : 4 * (crossings D : Int) ≤ tri a (3 * a - m) * tri b (3 * b - n)
  · obtain ⟨h, hX, hY, hM, hI⟩ : Few 2000000 L a b D sb sa := by
      rcases Nat.le_total a b with q | q
      · exact h.coarse_wide (by omega) hm hm2 (by omega) (by omega) q (by omega) hc
      · exact h.coarse (by omega) hm (by omega) (by omega) (by omega) ab (by omega) (by omega) (by omega) hc
    obtain ⟨s, s0, s1, s2, s3⟩ := influence hK hL a
    obtain ⟨s', s0', s1', s2', s3'⟩ := influence hK hL b
    obtain ⟨G, G1, G2, G3⟩ : ∃ G : Int, G ≤ 2 * a - 2 * s - 8 ∧ G ≤ 2 * b - 2 * s' - 8 ∧ (G = 2 * a - 2 * s - 8 ∨ G = 2 * b - 2 * s' - 8) := by
      rcases Int.le_total (2 * a - 2 * s - 8) (2 * b - 2 * s' - 8) with r | r
      · exact ⟨_, Int.le_refl _, r, Or.inl rfl⟩
      · exact ⟨_, r, Int.le_refl _, Or.inr rfl⟩
    have q3 := ratio_num (F := 3) (K := K) (a := a) (b := b) (s := s') (kc := 384000112000000000008) (by omega) (by exact_mod_cast r3) (by omega) (by omega) (by omega)
    have q2 : 3 * a = m + 1 → (384000112000000000008 : Int) + 8 * s' + 100 ≤ 2 * b - a := fun e =>
      ratio_num (F := 2) (K := K) (a := a) (b := b) (s := s') (kc := 384000112000000000008) (by omega) (by exact_mod_cast r2 e) (by omega) (by omega) (by omega)
    refine h.two hm hm2 hn (by omega) (by omega) hX hY hM hI (G := G)
      (h.GL_ge (by omega) (by omega) (by omega) (by omega) (by omega) hX hY (s := s) (s' := s') (by omega) (by omega) s1 s1' (by omega) (by omega) (by omega) (by omega) (by omega))
      (h.GR_ge (by omega) (by omega) (by omega) (by omega) (by omega) hX hY (s := s) (s' := s') (by omega) (by omega) s1 s1' (by omega) (by omega) (by omega) (by omega) (by omega))
      ?_ ?_ ?_ ?_ ?_ hg g0 g1
    · rcases G3 with r | r <;> omega
    · rw [KC_val]; omega
    · rw [KC_val]; omega
    · intro e; have := q2 e; rw [KC_val]; rcases G3 with r | r <;> omega
    · rw [KC_val]; rcases G3 with r | r <;> omega
  · omega
end

/-- how much better than the construction the best drawings of `K_{m,n}` are, for `m ≤ n` -/
def gain (m n : Nat) : Nat :=
  if m % 3 = 1 then
    if n % 3 = 1 then max (n / 3) (2 * (n / 3) - m / 3 - 1)
    else if n % 3 = 2 then 2 * (n / 3) - 1
    else 2 * (n / 3 - m / 3) - 1
  else if m % 3 = 2 ∧ n % 3 = 1 then 2 * (m / 3) - 1
  else 0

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

/-- a bound for all drawings, from a bound for the optimal ones -/
theorem lower_of {L N g : Nat} {m n : Nat} (hN : ∀ m n : Nat, N ≤ m → N ≤ n → ∃ (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat),
      (∀ D' : BookDrawing m n 3, crossings D ≤ crossings D') ∧ Close L ((m + 2) / 3) ((n + 2) / 3) D sb sa) (hm : N ≤ m) (hn : N ≤ n) (m1 : 1 ≤ m) (n1 : 1 ≤ n)
    (h : ∀ (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat), Close L ((m + 2) / 3) ((n + 2) / 3) D sb sa →
      tri (((m + 2) / 3 : Nat) : Int) (3 * (((m + 2) / 3 : Nat) : Int) - m) * tri (((n + 2) / 3 : Nat) : Int) (3 * (((n + 2) / 3 : Nat) : Int) - n) ≤ 4 * (crossings D : Int) + 4 * (g : Int)) (D : BookDrawing m n 3) :
    (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ crossings D + g := by
  obtain ⟨D', sb, sa, hD, hN⟩ := hN m n hm hn
  exact Nat.le_trans (from_tri (a := (m + 2) / 3) (b := (n + 2) / 3) (by omega) (by omega) (by omega) (by omega) m1 n1 (h D' sb sa hN)) (Nat.add_le_add_right (hD D) _)
/-- both parts interchanged -/
theorem swap_number {m n c : Nat} (h : IsBookCrossingNumber m n 3 c) : IsBookCrossingNumber n m 3 c := by
  obtain ⟨⟨D, hD⟩, hmin⟩ := h
  exact ⟨⟨other D, by rw [crossings_other]; exact hD⟩, fun D' => by rw [← crossings_other]; exact hmin _⟩
theorem lower_swap {m n g : Nat} (h : ∀ D : BookDrawing n m 3, (n - 1) * (n - 2) / 6 * ((m - 1) * (m - 2) / 6) ≤ crossings D + g) (D : BookDrawing m n 3) :
    (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ crossings D + g := by
  have := h (other D)
  rwa [crossings_other, Nat.mul_comm] at this

/-- **The construction is optimal** if neither number leaves the remainder 1 modulo 3. -/
theorem lower_zero : ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → m % 3 ≠ 1 → n % 3 ≠ 1 → ∀ D : BookDrawing m n 3, (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ crossings D := by
  obtain ⟨N, h⟩ := optimal_close 1000000
  have key : ∀ m n : Nat, N + 3000000000000000000000 ≤ m → m ≤ n → m % 3 ≠ 1 → n % 3 ≠ 1 → ∀ D : BookDrawing m n 3, (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ crossings D + 0 := fun m n hm hmn e1 e2 =>
    lower_of h (by omega) (by omega) (by omega) (by omega) fun D sb sa hN => by
      have := hN.low_zero (Nat.le_refl _) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
  refine ⟨N + 3000000000000000000000, fun m n hm hn e1 e2 D => ?_⟩
  rcases Nat.le_total m n with r | r
  · exact key m n hm r e1 e2 D
  · exact lower_swap (key n m hn r e2 e1) D
/-- **Only the second number leaves the remainder 1**, and it is not smaller than the first one. -/
theorem lower_second : ∃ N : Nat, ∀ m n : Nat, N ≤ m → m ≤ n → m % 3 ≠ 1 → n % 3 = 1 → ∀ D : BookDrawing m n 3,
    (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ crossings D + (if m % 3 = 2 then 2 * (m / 3) - 1 else 0) := by
  obtain ⟨N, h⟩ := optimal_close 1000000
  refine ⟨N + 3000000000000000000000, fun m n hm hmn e1 e2 => lower_of h (by omega) (by omega) (by omega) (by omega) fun D sb sa hN => ?_⟩
  exact hN.low_two (Nat.le_refl 1) (Nat.le_refl _) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by split <;> omega) (by split <;> omega)
/-- **Only the first number leaves the remainder 1**, and it is not larger than the second one. Here we need a bound for the quotient. -/
theorem lower_first (K : Nat) : ∃ N : Nat, ∀ m n : Nat, N ≤ m → m ≤ n → K * n + m ≤ (if n % 3 = 0 then 3 else 2) * (K * m) → m % 3 = 1 → n % 3 ≠ 1 → ∀ D : BookDrawing m n 3,
    (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ crossings D + (if n % 3 = 2 then 2 * (n / 3) - 1 else 2 * (n / 3 - m / 3) - 1) := by
  obtain ⟨N, h⟩ := optimal_close (1000000 * K)
  refine ⟨N + 6 * (K * (384000112000000000008 + 108)) + 3000000000000000000000, fun m n hm hmn r e1 e2 => lower_swap (lower_of h (by omega) (by omega) (by omega) (by omega) fun D sb sa hN => ?_)⟩
  have K1 : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with z | z
    · subst z; omega
    · exact z
  have p2 : K * m + K * 2 = 3 * (K * ((m + 2) / 3)) := by rw [Nat.mul_left_comm, ← Nat.mul_add]; exact congrArg (K * ·) (by omega)
  have p1 : K * n + (if n % 3 = 0 then 0 else K) = 3 * (K * ((n + 2) / 3)) := by
    rw [Nat.mul_left_comm]
    by_cases e0 : n % 3 = 0
    · rw [ite_eq_left e0]; exact congrArg (K * ·) (by omega)
    · rw [ite_eq_right e0]
      have : n + 1 = 3 * ((n + 2) / 3) := by omega
      rw [← this, Nat.mul_add, Nat.mul_one]
  refine hN.low_two K1 (Nat.le_refl _) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ (fun e => ?_) (by omega) ?_ (fun e => ?_)
  · by_cases e0 : n % 3 = 0
    · rw [ite_eq_left e0] at r p1; omega
    · rw [ite_eq_right e0] at r p1; omega
  · have e0 : ¬n % 3 = 0 := by omega
    rw [ite_eq_right e0] at r p1; omega
  · split <;> omega
  · rw [ite_eq_left (by omega : n % 3 = 2)]; omega
/-- **Both numbers leave the remainder 1.** -/
theorem lower_both (K : Nat) : ∃ N : Nat, ∀ m n : Nat, N ≤ m → m ≤ n → K * n + m ≤ 2 * (K * m) → m % 3 = 1 → n % 3 = 1 → ∀ D : BookDrawing m n 3,
    (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ crossings D + max (n / 3) (2 * (n / 3) - m / 3 - 1) := by
  obtain ⟨N, h⟩ := optimal_close (1000000 * K)
  refine ⟨N + 6 * (K * (384000112000000000008 + 108)) + 10, fun m n hm hmn r e1 e2 => lower_of h (by omega) (by omega) (by omega) (by omega) fun D sb sa hN => ?_⟩
  have K1 : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with z | z
    · subst z; omega
    · exact z
  have p1 : K * m + K * 2 = 3 * (K * ((m + 2) / 3)) := by rw [Nat.mul_left_comm, ← Nat.mul_add]; exact congrArg (K * ·) (by omega)
  have p2 : K * n + K * 2 = 3 * (K * ((n + 2) / 3)) := by rw [Nat.mul_left_comm, ← Nat.mul_add]; exact congrArg (K * ·) (by omega)
  have p3 := Nat.mul_le_mul_left K hmn
  have p4 := Nat.mul_le_mul_right n K1
  obtain ⟨s, z⟩ := sized K1 (Nat.le_refl _) (a := (m + 2) / 3) (b := (n + 2) / 3) (by omega) (by omega) (by omega) (by omega)
  have g1 := Nat.le_max_left (n / 3) (2 * (n / 3) - m / 3 - 1)
  have g2 := Nat.le_max_right (n / 3) (2 * (n / 3) - m / 3 - 1)
  exact hN.low_both z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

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

/-- **The exact values.** For every `K` there is an `N` such that the 3-page crossing number of `K_{m,n}` is `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋ - gain m n` for all `m` and `n` with `N ≤ m ≤ n`,
where we need `n ≤ (3 - 1 / K) m` if `m` leaves the remainder 1 modulo 3 and `n` is divisible by 3, and `n ≤ (2 - 1 / K) m` if `m` leaves the remainder 1 and `n` is not divisible by 3. -/
theorem exact_values_best (K : Nat) : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → m ≤ n → (m % 3 = 1 → K * n + m ≤ (if n % 3 = 0 then 3 else 2) * (K * m)) → IsBookCrossingNumber m n 3 c →
    c + gain m n = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨N0, h0⟩ := lower_zero
  obtain ⟨N1, h1⟩ := lower_second
  obtain ⟨N2, h2⟩ := lower_first K
  obtain ⟨N3, h3⟩ := lower_both K
  refine ⟨N0 + N1 + N2 + N3 + 4, fun m n c hm hmn r hc => Nat.le_antisymm (upper_exact (by omega) hmn hc) ?_⟩
  obtain ⟨⟨D, hD⟩, _⟩ := hc
  rw [← hD]
  unfold gain
  by_cases e1 : m % 3 = 1
  · have r := r e1
    rw [ite_eq_left e1]
    by_cases e2 : n % 3 = 1
    · rw [ite_eq_right (by omega)] at r
      rw [ite_eq_left e2]; exact h3 m n (by omega) hmn r e1 e2 D
    · rw [ite_eq_right e2]; exact h2 m n (by omega) hmn r e1 e2 D
  · rw [ite_eq_right e1]
    by_cases e2 : n % 3 = 1
    · have := h1 m n (by omega) hmn e1 e2 D
      by_cases e3 : m % 3 = 2
      · rw [ite_eq_left ⟨e3, e2⟩]; rwa [ite_eq_left e3] at this
      · rw [ite_eq_right (fun h => e3 h.1)]; rwa [ite_eq_right e3] at this
    · rw [ite_eq_right (fun h => e2 h.2)]
      exact h0 m n (by omega) (by omega) e1 e2 D

/-- for `m ≤ n`, the construction is not optimal in all other cases -/
theorem gain_pos {m n : Nat} (hm : 4 ≤ m) (hmn : m ≤ n) (h : m % 3 = 1 ∨ m % 3 = 2 ∧ n % 3 = 1) : 0 < gain m n := by
  unfold gain
  by_cases e1 : m % 3 = 1
  · rw [ite_eq_left e1]
    by_cases e2 : n % 3 = 1
    · rw [ite_eq_left e2]; exact Nat.lt_of_lt_of_le (by omega) (Nat.le_max_left _ _)
    · rw [ite_eq_right e2]; split <;> omega
  · rw [ite_eq_right e1, ite_eq_left (by omega)]; omega
/-- **For which large `m` and `n` is the construction optimal?** If and only if neither `m` nor `n` leaves the remainder 1 modulo 3,
or exactly one of them leaves the remainder 1 and the other one is divisible by 3 and smaller. -/
theorem optimal_iff : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → N ≤ n → IsBookCrossingNumber m n 3 c →
    (c = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ↔ (m % 3 ≠ 1 ∧ n % 3 ≠ 1) ∨ (m % 3 = 1 ∧ n % 3 = 0 ∧ n < m) ∨ (n % 3 = 1 ∧ m % 3 = 0 ∧ m < n)) := by
  obtain ⟨N0, h0⟩ := lower_zero
  obtain ⟨N1, h1⟩ := lower_second
  have key : ∀ m n c : Nat, N0 + N1 + 4 ≤ m → m ≤ n → IsBookCrossingNumber m n 3 c →
      (c = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ↔ (m % 3 ≠ 1 ∧ n % 3 ≠ 1) ∨ (m % 3 = 0 ∧ n % 3 = 1)) := fun m n c hm hmn h => by
    have up := upper_exact (by omega) hmn h
    refine ⟨fun e => ?_, fun e => Nat.le_antisymm (Nat.le_trans (Nat.le_add_right _ _) up) ?_⟩
    · by_cases r : m % 3 = 1 ∨ m % 3 = 2 ∧ n % 3 = 1
      · have := gain_pos (by omega) hmn r
        omega
      · omega
    · obtain ⟨⟨D, hD⟩, _⟩ := h
      rw [← hD]
      rcases e with e | e
      · exact h0 m n (by omega) (by omega) e.1 e.2 D
      · have := h1 m n (by omega) hmn (by omega) e.2 D
        rwa [ite_eq_right (by omega)] at this
  refine ⟨N0 + N1 + 4, fun m n c hm hn h => ?_⟩
  rcases Nat.le_total m n with r | r
  · rw [key m n c hm r h]; omega
  · rw [Nat.mul_comm ((m - 1) * (m - 2) / 6), key n m c hn r (swap_number h)]; omega
end BookCrossing.Stable
