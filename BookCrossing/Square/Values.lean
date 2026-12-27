import BookCrossing.Optimal.Exists
import BookCrossing.One.Main
import BookCrossing.Square.Bounded
/-!
# The crossing number for large `m` and `n` if the number of wrong edges is bounded

Let `U = ⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋` be the number of crossings of the construction by de Klerk, Pasechnik and Salazar. A best drawing is close to the construction, and in the two cases below it has at most a constant number of
wrong edges between opposite groups, so that `Few.lower` applies.

* `lower_ratio`: if `m ≡ 1 (mod 3)` and `m ≤ n ≤ K m`, then every drawing has at least `U - w m n k l` crossings for suitable `k` and `l`.
* `exact_rest`: The crossing number is `U - gain m n` for all large `m ≤ n`, if `m` does not leave the remainder 1 modulo 3.
* `optimal_iff`: for which large `m` and `n` the construction is optimal
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

/-! ## From the numbers `tri` to the construction -/
theorem CF_ge {κ κ' k : Int} (hκ : 1 ≤ κ) (hκ' : 1 ≤ κ') (hk : 1 ≤ k) : k ≤ CF κ κ' k := by
  have hM : 1 ≤ M1 κ κ' := by
    unfold M1
    have := Int.mul_le_mul (by omega : 1 ≤ 3 * (2 * (5 * κ) + 1)) (by omega : 1 ≤ 3 * (2 * (5 * κ') + 1)) (by omega) (by omega)
    omega
  have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ 10 * M1 κ κ' + 1) (by omega : 0 ≤ k)
  unfold CF; omega

/-- from `tri` to the number of crossings of the construction -/
theorem from_tri {m n a b c : Nat} {g : Int} (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 2) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (m1 : 2 ≤ m) (n1 : 2 ≤ n) (h : tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (c : Int) + 4 * g) :
    ((m : Int) - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ c + g := by
  have u := floor_any hm hm2 (by omega)
  have v := floor_any hn hn2 (by omega)
  rw [← U_cast m1 n1]
  generalize (m - 1) * (m - 2) / 6 = P at u ⊢
  generalize (n - 1) * (n - 2) / 6 = Q at v ⊢
  have q := Int.mul_le_mul u v (by omega) (Int.le_trans (by omega) u)
  have q2 : (2 * P * (2 * Q) : Int) = 4 * ((P * Q : Nat) : Int) := by push_cast; grind
  omega

/-- **The lower bound** for `m ≡ 1 (mod 3)` and bounded `n / m` -/
theorem lower_ratio : LowerRatio := by
  intro K
  obtain ⟨C, hC⟩ : ∃ C : Int, C = CF (K + 1) 2 (K + 2) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Int, B = 200000 * ((K + 2) * (M1 (K + 1) 2 * M1 (K + 1) 2)) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Int, A = 1000000000000000000000000 * (C * (C * C)) := ⟨_, rfl⟩
  obtain ⟨N, h⟩ := optimal_close 1000000000000000000000000
  refine ⟨N + 3 * (A.toNat + B.toNat) + 100, fun m n hm hmn hn e1 D => ?_⟩
  have K1 : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with z | z
    · subst z; omega
    · exact z
  obtain ⟨D', sb, sa, hD, near⟩ := h m n (by omega) (by omega)
  obtain ⟨a, ha⟩ : ∃ a, a = (m + 2) / 3 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (n + 2) / 3 := ⟨_, rfl⟩
  rw [← ha, ← hb] at near
  have CK : (K : Int) + 2 ≤ C := by rw [hC]; exact CF_ge (by omega) (by decide) (by omega)
  have wl := fun k l => w_low (m := m) (n := n) (a := a) (b := b) (by omega) k l
  have res : ∃ k l : Nat, tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (crossings D' : Int) + 4 * w m n k l := by
    by_cases hc : 4 * (crossings D' : Int) ≤ tri a (3 * a - m) * tri b (3 * b - n)
    · have hba : (b : Int) ≤ K * a := by
        have p : K * m + 2 * K = 3 * (K * a) := by
          have : m + 2 = 3 * a := by omega
          calc K * m + 2 * K = K * (m + 2) := by rw [Nat.mul_add, Nat.mul_comm K 2]
            _ = K * (3 * a) := by rw [this]
            _ = _ := Nat.mul_left_comm _ _ _
        exact_mod_cast (by omega : b ≤ K * a)
      have e : ((K : Int) + 1) * a = K * a + a := by rw [Int.add_mul, Int.one_mul]
      have few := near.coarse_core (by omega) (by omega) (by omega) (δ := 1) (S := a + b * 1) (κ := K + 1) (κ' := 2) (k := K + 2) (by decide) rfl (by omega) (by omega) (by omega) (by decide) (by rw [e]; omega) (by omega) (by omega) (by omega)
        (by rw [← hB]; omega) (by rw [← hB]; omega) hc
      rw [← hC] at few
      have z : Large C 1000000000000000000000000 a b := ⟨by omega, by decide, by rw [← hA]; omega, by rw [← hA]; omega⟩
      have k3 := z.num
      have z1 := z.ha
      have Ca := Int.mul_le_mul_of_nonneg_right (by omega : (K : Int) ≤ C) (by omega : (0 : Int) ≤ a)
      have Cb := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ C) (by omega : (0 : Int) ≤ b)
      rcases few.lower z (by omega) (by omega) (by omega) (by omega) (fun _ => by omega) (fun _ => by omega) hc with g | ⟨g, g1, _, g2⟩ | ⟨_, g⟩ | ⟨g1, k, l, g⟩
      · exact ⟨0, 0, by rw [w_zero]; omega⟩
      · rcases (by omega : n + 1 = 3 * b ∨ n + 2 = 3 * b) with r | r
        · refine ⟨1, 1, ?_⟩
          have := (wl 1 1).2.1 r
          simp only [Int.ofNat_one] at this; omega
        · refine ⟨1, 0, ?_⟩
          have := (wl 1 0).2.2 r
          simp only [Int.ofNat_one, Int.ofNat_zero] at this; omega
      · exact g
      · refine ⟨1, 0, ?_⟩
        have := (wl 1 0).2.2 g1
        have := w_other (m := n) (n := m) (by omega) (by omega) k l
        rw [e1, ite_eq_right (by decide)] at this
        simp only [Int.ofNat_one, Int.ofNat_zero] at *; omega
    · exact ⟨0, 0, by rw [w_zero]; omega⟩
  obtain ⟨k, l, h⟩ := res
  refine ⟨k, l, Int.le_trans (from_tri (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h) ?_⟩
  have := hD D
  omega

/-! ## The other remainders of `m` -/
/-- both parts interchanged -/
theorem swap_number {m n c : Nat} (h : IsBookCrossingNumber m n 3 c) : IsBookCrossingNumber n m 3 c := by
  obtain ⟨⟨D, hD⟩, hmin⟩ := h
  exact ⟨⟨other D, by rw [crossings_other]; exact hD⟩, fun D' => by rw [← crossings_other]; exact hmin _⟩
/-- the number `gain m n` if `m` does not leave the remainder 1 modulo 3 -/
theorem gain_rest {m n : Nat} (e : m % 3 ≠ 1) : gain m n = if m % 3 = 2 ∧ n % 3 = 1 then 2 * (m / 3) - 1 else 0 := by unfold gain; rw [ite_eq_right e]
/-- **The upper bound** for all `4 ≤ m ≤ n` -/
theorem upper_rest {m n c : Nat} (hm : 4 ≤ m) (hmn : m ≤ n) (e1 : m % 3 ≠ 1) (h : IsBookCrossingNumber m n 3 c) : c + gain m n ≤ (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  rw [gain_rest e1]
  by_cases e : m % 3 = 2 ∧ n % 3 = 1
  · have k := crossing_number_one_mod_three_lt n m c e.2 (by omega) hm (by omega) (swap_number h)
    rw [ite_eq_right (by omega), ite_eq_left e.1, Nat.mul_comm ((n - 1) * (n - 2) / 6)] at k
    rw [ite_eq_left e]; exact k
  · rw [ite_eq_right e]; exact Nat.le_trans (h.2 _) (drawing_crossings m n)
/-- **The lower bound** if `m` does not leave the remainder 1 modulo 3 -/
theorem lower_rest : ∃ N : Nat, ∀ m n : Nat, N ≤ m → m ≤ n → m % 3 ≠ 1 → ∀ D : BookDrawing m n 3, (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ crossings D + gain m n := by
  obtain ⟨N, h⟩ := optimal_close 1000000000000000000000000
  refine ⟨N + 30000000000000000000000000000000000000000000, fun m n hm hmn e1 D => ?_⟩
  obtain ⟨D', sb, sa, hD, near⟩ := h m n (by omega) (by omega)
  obtain ⟨a, ha⟩ : ∃ a, a = (m + 2) / 3 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (n + 2) / 3 := ⟨_, rfl⟩
  rw [← ha, ← hb] at near
  have r0 : ((gain m n : Nat) : Int) = if m % 3 = 2 ∧ n % 3 = 1 then 2 * ((m / 3 : Nat) : Int) - 1 else 0 := by rw [gain_rest e1]; split <;> omega
  have res : tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (crossings D' : Int) + 4 * (gain m n : Nat) := by
    by_cases hc : 4 * (crossings D' : Int) ≤ tri a (3 * a - m) * tri b (3 * b - n)
    · have few := near.coarse_wide (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hc
      have z : Large 2000000 1000000000000000000000000 a b := ⟨by decide, by decide, by omega, by omega⟩
      have k3 := z.num.2.2.2
      rcases few.lower z (by omega) (by omega) (by omega) (by omega) (fun _ => by omega) (fun _ => by omega) hc with g | ⟨g, g1, g2, g3⟩ | ⟨g1, _⟩ | ⟨g1, k, l, g⟩
      · omega
      · rw [r0, ite_eq_left (by omega)]; omega
      · omega
      · have := w_other (m := n) (n := m) (by omega) (by omega) k l
        rw [r0]
        rcases (by omega : m % 3 = 0 ∨ m % 3 = 2) with e | e
        · rw [e, ite_eq_right (by decide), Int.ofNat_zero, Int.zero_mul] at this
          rw [ite_eq_right (by omega)]; omega
        · rw [ite_eq_left e, e] at this
          rw [ite_eq_left ⟨e, by omega⟩]; omega
    · omega
  have k := from_tri (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) res
  rw [← U_cast (by omega) (by omega)] at k
  have := hD D
  omega
/-- **The exact values** if `m` does not leave the remainder 1 modulo 3 -/
theorem exact_rest : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → m ≤ n → m % 3 ≠ 1 → IsBookCrossingNumber m n 3 c → c + gain m n = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨N, h⟩ := lower_rest
  refine ⟨N + 4, fun m n c hm hmn e1 hc => Nat.le_antisymm (upper_rest (by omega) hmn e1 hc) ?_⟩
  obtain ⟨⟨D, hD⟩, _⟩ := hc
  rw [← hD]; exact h m n (by omega) hmn e1 D

/-- **For which large `m` and `n` is the construction optimal?** If and only if neither `m` nor `n` leaves the remainder 1 modulo 3,
or exactly one of them leaves the remainder 1 and the other one is divisible by 3 and smaller. -/
theorem optimal_iff : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → N ≤ n → IsBookCrossingNumber m n 3 c →
    (c = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ↔ (m % 3 ≠ 1 ∧ n % 3 ≠ 1) ∨ (m % 3 = 1 ∧ n % 3 = 0 ∧ n < m) ∨ (n % 3 = 1 ∧ m % 3 = 0 ∧ m < n)) := by
  obtain ⟨N, h0⟩ := exact_rest
  have key : ∀ m n c : Nat, N + 4 ≤ m → m ≤ n → IsBookCrossingNumber m n 3 c →
      (c = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ↔ (m % 3 ≠ 1 ∧ n % 3 ≠ 1) ∨ (m % 3 = 0 ∧ n % 3 = 1)) := fun m n c hm hmn h => by
    by_cases e : m % 3 = 1
    · have k := crossing_number_one_mod_three_lt m n c e (by omega) (by omega) (by omega) h
      have : 0 < (if n % 3 = 1 then n / 3 else if n % 3 = 2 then 2 * (n / 3) - 1 else 2 * (n / 3 - m / 3) - 1) := by split <;> (try split) <;> omega
      omega
    · have k := h0 m n c (by omega) hmn e h
      rw [gain_rest e] at k
      split at k <;> omega
  refine ⟨N + 4, fun m n c hm hn h => ?_⟩
  rcases Nat.le_total m n with r | r
  · rw [key m n c hm r h]; omega
  · rw [Nat.mul_comm ((m - 1) * (m - 2) / 6), key n m c hn r (swap_number h)]; omega
end BookCrossing.Stable
