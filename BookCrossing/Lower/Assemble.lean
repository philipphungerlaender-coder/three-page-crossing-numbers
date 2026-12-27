import BookCrossing.Exact.Values
import BookCrossing.Lower.Reduce
/-!
# The lower bound for `m = 3 a + 1` and `m ≤ n ≤ K m`

For `n ≤ 5 m / 3` this is the theorem for small quotients. Otherwise a best drawing is close to the construction and has only few wrong edges, and `Few.reduce` and `Main.lower` give the bound.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

/-- the lower bound in the main case -/
def MainLower : Prop := ∀ (m n L a b : Nat) (C : Int) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (c : Nat) (μ τ β : Int), Main C L a b D sb sa c μ τ β → Big C L a b →
  m + 2 = 3 * a → n ≤ 3 * b → 3 * b ≤ n + 2 → ∃ k l : Nat, tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (crossings D : Int) + 4 * w m n k l

/-- a small quotient -/
theorem lower_small : ∃ N : Nat, ∀ m n : Nat, N ≤ m → m ≤ n → 3 * n ≤ 5 * m → m % 3 = 1 → ∀ D : BookDrawing m n 3,
    ∃ k l : Nat, (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ (crossings D : Int) + w m n k l := by
  obtain ⟨N1, h1⟩ := lower_first 3
  obtain ⟨N2, h2⟩ := lower_both 3
  refine ⟨N1 + N2 + 4, fun m n hm hmn hr e1 D => ?_⟩
  have key : ∀ g : Nat, (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ crossings D + g → ∀ k l : Nat, (g : Int) ≤ w m n k l →
      ((m : Int) - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ (crossings D : Int) + w m n k l := fun g h k l r => by
    rw [← U_cast (by omega) (by omega)]
    have : (((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) : Nat) : Int) ≤ ((crossings D + g : Nat) : Int) := by exact_mod_cast h
    omega
  have wl := fun k l => w_low (m := m) (n := n) (a := (m + 2) / 3) (b := (n + 2) / 3) (by omega) k l
  by_cases e2 : n % 3 = 1
  · have h := h2 m n (by omega) hmn (by omega) e1 e2 D
    have a1 := (wl 1 0).2.2 (by omega)
    have a2 := (wl 1 1).2.2 (by omega)
    simp only [Int.ofNat_one, Int.ofNat_zero] at a1 a2
    rcases Nat.le_total (n / 3) (2 * (n / 3) - m / 3 - 1) with q | q
    · rw [Nat.max_eq_right q] at h
      exact ⟨1, 1, key _ h _ _ (by omega)⟩
    · rw [Nat.max_eq_left q] at h
      exact ⟨1, 0, key _ h _ _ (by omega)⟩
  · have h := h1 m n (by omega) hmn (by split <;> omega) e1 e2 D
    refine ⟨1, 1, key _ h _ _ ?_⟩
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 2) with e3 | e3
    · have a2 := (wl 1 1).1 (by omega)
      rw [ite_eq_right (by omega)]
      simp only [Int.ofNat_one] at a2
      omega
    · have a2 := (wl 1 1).2.1 (by omega)
      rw [ite_eq_left (by omega)]
      simp only [Int.ofNat_one] at a2
      omega

theorem CF_ge {κ κ' k : Int} (hκ : 1 ≤ κ) (hκ' : 1 ≤ κ') (hk : 1 ≤ k) : k ≤ CF κ κ' k := by
  have hM : 1 ≤ M1 κ κ' := by
    unfold M1
    have := Int.mul_le_mul (by omega : 1 ≤ 3 * (2 * (5 * κ) + 1)) (by omega : 1 ≤ 3 * (2 * (5 * κ') + 1)) (by omega) (by omega)
    omega
  have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ 10 * M1 κ κ' + 1) (by omega : 0 ≤ k)
  unfold CF; omega

/-- from `tri` to the number of crossings of the construction -/
theorem from_tri' {m n a b c : Nat} {g : Int} (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 2) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (m1 : 2 ≤ m) (n1 : 2 ≤ n) (h : tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (c : Int) + 4 * g) :
    ((m : Int) - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ c + g := by
  have u := floor_any hm hm2 (by omega)
  have v := floor_any hn hn2 (by omega)
  rw [← U_cast m1 n1]
  generalize (m - 1) * (m - 2) / 6 = P at u ⊢
  generalize (n - 1) * (n - 2) / 6 = Q at v ⊢
  have q := Int.mul_le_mul u v (by omega) (Int.le_trans (by omega) u)
  have q2 : (2 * P * (2 * Q) : Int) = 4 * ((P * Q : Nat) : Int) := by push_cast; grind
  omega

/-- **The lower bound for all `n ≤ K m`.** -/
theorem lower_ratio_of (main : MainLower) : LowerRatio := by
  intro K
  obtain ⟨N1, h1⟩ := lower_small
  obtain ⟨C, hC⟩ : ∃ C : Int, C = CF (K + 1) 2 (K + 2) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Int, B = 200000 * ((K + 2) * (M1 (K + 1) 2 * M1 (K + 1) 2)) := ⟨_, rfl⟩
  obtain ⟨N2, h2⟩ := optimal_close ((G0 C).toNat + 1000000)
  refine ⟨N1 + N2 + 3 * ((G0 C).toNat + B.toNat) + 100, fun m n hm hmn hn e1 D => ?_⟩
  by_cases r : 3 * n ≤ 5 * m
  · exact h1 m n (by omega) hmn r e1 D
  · have K1 : 1 ≤ K := by
      rcases Nat.eq_zero_or_pos K with z | z
      · subst z; omega
      · exact z
    obtain ⟨D', sb, sa, hD, near⟩ := h2 m n (by omega) (by omega)
    obtain ⟨a, ha⟩ : ∃ a, a = (m + 2) / 3 := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = (n + 2) / 3 := ⟨_, rfl⟩
    rw [← ha, ← hb] at near
    have res : ∃ k l : Nat, tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (crossings D' : Int) + 4 * w m n k l := by
      by_cases hc : 4 * (crossings D' : Int) ≤ tri a (3 * a - m) * tri b (3 * b - n)
      · have hba : b ≤ K * a := by
          have p : K * m + 2 * K = 3 * (K * a) := by
            have : m + 2 = 3 * a := by omega
            calc K * m + 2 * K = K * (m + 2) := by rw [Nat.mul_add, Nat.mul_comm K 2]
              _ = K * (3 * a) := by rw [this]
              _ = _ := Nat.mul_left_comm _ _ _
          omega
        have hba' : (b : Int) ≤ K * a := by exact_mod_cast hba
        have e : ((K : Int) + 1) * a = K * a + a := by rw [Int.add_mul, Int.one_mul]
        have few := near.coarse_core (by omega) (by omega) (by omega) (δ := 1) (S := a + b * 1) (κ := K + 1) (κ' := 2) (k := K + 2) (by decide) rfl (by omega) (by omega) (by omega) (by decide) (by rw [e]; omega) (by omega) (by omega) (by omega)
          (by rw [← hB]; omega) (by rw [← hB]; omega) hc
        rw [← hC] at few
        have hCK : (K : Int) + 2 ≤ C := by rw [hC]; exact CF_ge (by omega) (by decide) (by omega)
        have z : Big C ((G0 C).toNat + 1000000) a b := ⟨by omega, by omega, by omega, by omega, Int.le_trans hba' (Int.mul_le_mul_of_nonneg_right (by omega) (by omega))⟩
        rcases few.reduce z (by omega) (by omega) (by omega) (by omega) with g | ⟨c, μ, τ, β, g⟩
        · exact g
        · exact main _ _ _ _ _ _ _ _ _ _ _ _ _ g z (by omega) (by omega) (by omega)
      · exact ⟨0, 0, by rw [w_zero]; omega⟩
    obtain ⟨k, l, h⟩ := res
    refine ⟨k, l, Int.le_trans (from_tri' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h) ?_⟩
    have := hD D
    omega
end BookCrossing.Stable
