import BookCrossing.Square.Start
import BookCrossing.Lower.Ratio
/-!
# The 3-page crossing number of `K_{m,n}` for all large `m ≤ n`, where `n ≤ (δ - ε) m²` is needed if `m` leaves the remainder 1 modulo 3

Here `δ = 4 - 8 √2 / 3` if `n` leaves the remainder 0 or 1, and `δ = 4 / 9` if `n` leaves the remainder 2. In terms of a quotient `p / q` with `n ≤ (p / q) m²`, the conditions are `p < q` and `72 p q < 16 q² + 9 p²` in the first case, and `9 p < 4 q` in the second case.

* `lower_below`: the lower bound for `m = 3 a + 1`
* `exact_below`: the crossing number
* `exact_fifth`: the case `n ≤ m² / 5`

`Ratio.above_all` shows that the numbers `4 - 8 √2 / 3` and `4 / 9` cannot be replaced by larger ones.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

/-- `10 ^ 24` -/
local notation "𝓔" => (1000000000000000000000000 : Int)

/-! ## Numbers -/
/-- the conditions for `p / q` -/
theorem quot_small {p q : Int} (p0 : 0 ≤ p) (h : (p < q ∧ 72 * (p * q) < 16 * (q * q) + 9 * (p * p)) ∨ 9 * p < 4 * q) : 9 * p ≤ 4 * q ∧ 1 ≤ q := by
  rcases h with ⟨h1, h2⟩ | h
  · refine ⟨?_, by omega⟩
    refine Int.not_lt.1 fun g => ?_
    have k := Int.mul_nonneg (by omega : 0 ≤ 3 * p - q) (by omega : 0 ≤ q - p)
    have e : (3 * p - q) * (q - p) = 4 * (p * q) - 3 * (p * p) - q * q := by grind
    have pp := mul_self_nonneg p
    have qq := mul_self_nonneg q
    omega
  · omega
/-- from `n ≤ (p / q) m²` to the numbers `a` and `b` -/
theorem quot_num {m n a b p q : Nat} (hm : m ≤ 3 * a) (hn2 : 3 * b ≤ n + 2) (h : q * n ≤ p * (m * m)) (h9 : 9 * p ≤ 4 * q) (q0 : 1 ≤ q) (ha : 10 ≤ a) : q * b ≤ 3 * (p * (a * a)) + q ∧ b ≤ 2 * (a * a) := by
  have k1 := Nat.mul_le_mul hm hm
  have e1 : 3 * a * (3 * a) = 9 * (a * a) := by grind
  rw [e1] at k1
  have k2 := Nat.mul_le_mul_left p k1
  have k3 := Nat.mul_le_mul_left q hn2
  have e2 : q * (3 * b) = 3 * (q * b) := by grind
  have e3 : q * (n + 2) = q * n + 2 * q := by grind
  have e4 : p * (9 * (a * a)) = 9 * (p * (a * a)) := by grind
  rw [e2, e3] at k3
  rw [e4] at k2
  have k4 : q * b ≤ 3 * (p * (a * a)) + q := by omega
  refine ⟨k4, ?_⟩
  have k5 := Nat.mul_le_mul_right (a * a) h9
  have e5 : 9 * p * (a * a) = 9 * (p * (a * a)) := Nat.mul_assoc _ _ _
  have e6 : 4 * q * (a * a) = 4 * (q * (a * a)) := Nat.mul_assoc _ _ _
  rw [e5, e6] at k5
  have k6 : q * (3 * b) ≤ q * (4 * (a * a) + 3) := by
    have e7 : q * (4 * (a * a) + 3) = 4 * (q * (a * a)) + 3 * q := by grind
    omega
  have k7 := Nat.le_of_mul_le_mul_left k6 q0
  have := Nat.mul_le_mul ha ha
  omega

/-! ## The sizes of the corners -/
/-- one more wrong edge at a corner saves nothing if there are already `m / 3` of them -/
theorem bonus_step (e k : Nat) : bonus e (k + 1) ≤ bonus e k + k := by
  unfold bonus
  have h : (k + 1) * (k + 1 - 1) = k * (k - 1) + 2 * k := by
    rcases k with _ | k
    · decide
    · rw [Nat.add_sub_cancel, Nat.add_sub_cancel]; grind
  have h2 : (k + 1 - 1) * (k + 1 - 1) = k * k := by rw [Nat.add_sub_cancel]
  rw [h, h2]
  split
  · omega
  · rcases k with _ | k
    · decide
    · rw [Nat.add_sub_cancel]
      have e : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by grind
      omega
/-- **Only `k, l ≤ m / 3` matter** if `n` is at most about `2 m² / 3`. -/
theorem w_third {m n : Nat} (hm : 3 ≤ m) (hn : n / 3 + m / 3 ≤ 2 * (m / 3 * (m / 3))) (k l : Nat) : ∃ k' l', k' ≤ m / 3 ∧ l' ≤ m / 3 ∧ w m n k l ≤ w m n k' l' := by
  obtain ⟨s, t, e, e', hs, ht, h⟩ := w_eq m n
  -- one step
  have stp : ∀ (u : Int) (i : Nat), u ≤ 1 → m / 3 ≤ i → ((n / 3 : Nat) : Int) * ((i + 1 : Nat) : Int) - (m / 3 : Nat) * (((i + 1 : Nat) : Int) * ((i + 1 : Nat) : Int) - u * ((i + 1 : Nat) : Int)) + i ≤
      ((n / 3 : Nat) : Int) * i - (m / 3 : Nat) * ((i : Int) * i - u * i) := by
    intro u i hu hi
    have g : 1 ≤ m / 3 := by omega
    generalize n / 3 = b at *
    generalize m / 3 = a at *
    have k1 := Int.mul_nonneg (by omega : (0 : Int) ≤ a) (by omega : 0 ≤ 1 - u)
    have hn' := Int.ofNat_le.2 hn
    push_cast at hn' ⊢
    have k2 := Int.mul_nonneg (by omega : (0 : Int) ≤ 2 * a - 1) (by omega : (0 : Int) ≤ i - a)
    have e1 : (b : Int) * (i + 1) - a * ((i + 1) * (i + 1) - u * (i + 1)) + i = b * i - a * (i * i - u * i) + (b - a * (1 - u) - ((2 * a - 1) * (i - a)) - (2 * (a * a) - a)) := by grind
    rw [e1]
    omega
  have one : ∀ d k l, k ≤ m / 3 + d → ∃ k', k' ≤ m / 3 ∧ w m n k l ≤ w m n k' l := by
    intro d
    induction d with
    | zero => exact fun k l hk => ⟨k, by omega, Int.le_refl _⟩
    | succ d ih =>
      intro k l hk
      rcases (by omega : k ≤ m / 3 + d ∨ k = m / 3 + d + 1) with g | g
      · exact ih k l g
      · subst g
        obtain ⟨k', k1, k2⟩ := ih (m / 3 + d) l (Nat.le_refl _)
        refine ⟨k', k1, Int.le_trans ?_ k2⟩
        have c := stp s (m / 3 + d) hs (by omega)
        have q := bonus_step e (m / 3 + d)
        have p : ((m / 3 + d + 1 : Nat) : Int) * l = ((m / 3 + d : Nat) : Int) * l + l := by push_cast; grind
        rw [h, h, p]
        omega
  have two : ∀ d k l, l ≤ m / 3 + d → ∃ l', l' ≤ m / 3 ∧ w m n k l ≤ w m n k l' := by
    intro d
    induction d with
    | zero => exact fun k l hk => ⟨l, by omega, Int.le_refl _⟩
    | succ d ih =>
      intro k l hk
      rcases (by omega : l ≤ m / 3 + d ∨ l = m / 3 + d + 1) with g | g
      · exact ih k l g
      · subst g
        obtain ⟨k', k1, k2⟩ := ih k (m / 3 + d) (Nat.le_refl _)
        refine ⟨k', k1, Int.le_trans ?_ k2⟩
        have c := stp t (m / 3 + d) ht (by omega)
        have q := bonus_step e' (m / 3 + d)
        have p : (k : Int) * ((m / 3 + d + 1 : Nat) : Int) = k * ((m / 3 + d : Nat) : Int) + k := by push_cast; grind
        rw [h, h, p]
        omega
  obtain ⟨k', k1, k2⟩ := one k k l (by omega)
  obtain ⟨l', l1, l2⟩ := two l k' l (by omega)
  exact ⟨k', l', k1, l1, Int.le_trans k2 l2⟩

/-! ## The theorems -/
/-- **The lower bound** for `m = 3 a + 1` and `n ≤ (p / q) m²`. -/
theorem lower_below (p q : Nat) : ∃ N : Nat, ∀ m n : Nat, N ≤ m → m ≤ n → q * n ≤ p * (m * m) → (n % 3 ≠ 2 ∧ p < q ∧ 72 * (p * q) < 16 * (q * q) + 9 * (p * p)) ∨ (n % 3 = 2 ∧ 9 * p < 4 * q) → m % 3 = 1 →
    ∀ D : BookDrawing m n 3, ∃ k l : Nat, (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ (crossings D : Int) + w m n k l := by
  obtain ⟨x, hx⟩ : ∃ x : Nat, x = 500 * (q * q) + 1000 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Nat, Q = 1000000000000000000000000 * (x * x) := ⟨_, rfl⟩
  obtain ⟨N1, h1⟩ := lower_ratio (2 * Q)
  obtain ⟨N2, h2⟩ := optimal_close (1000000000000000000000000 + 2 * x)
  refine ⟨N1 + N2 + 3 * (10000000000000 * (Q * Q)) + 100, fun m n hm hmn hn hr e1 D => ?_⟩
  by_cases r : n ≤ 2 * Q * m
  · exact h1 m n (by omega) hmn r e1 D
  · obtain ⟨D', sb, sa, hD, near⟩ := h2 m n (by omega) (by omega)
    obtain ⟨a, ha⟩ : ∃ a, a = (m + 2) / 3 := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = (n + 2) / 3 := ⟨_, rfl⟩
    rw [← ha, ← hb] at near
    -- the conditions for `p / q`
    have hr' : ((p : Int) < q ∧ 72 * ((p : Int) * q) < 16 * ((q : Int) * q) + 9 * ((p : Int) * p)) ∨ 9 * (p : Int) < 4 * q := by
      rcases hr with ⟨_, h3, h4⟩ | ⟨_, h3⟩
      · refine Or.inl ⟨by omega, ?_⟩
        have h4' := Int.ofNat_lt.2 h4
        push_cast at h4'
        exact h4'
      · exact Or.inr (by omega)
    obtain ⟨h9, q0⟩ := quot_small (Int.natCast_nonneg p) hr'
    obtain ⟨n1, n2⟩ := quot_num (m := m) (n := n) (a := a) (b := b) (p := p) (q := q) (by omega) (by omega) hn (by omega) (by omega) (by omega)
    have n1' := Int.ofNat_le.2 n1
    have n2' := Int.ofNat_le.2 n2
    push_cast at n1' n2'
    -- `b` is large
    have hab : Q * a ≤ b := by
      have k1 : 2 * Q * m = 2 * (Q * m) := Nat.mul_assoc _ _ _
      have k2 := Nat.mul_le_mul_left Q (by omega : 3 * a ≤ 2 * m)
      have k3 : Q * (3 * a) = 3 * (Q * a) := Nat.mul_left_comm _ _ _
      have k4 : Q * (2 * m) = 2 * (Q * m) := Nat.mul_left_comm _ _ _
      omega
    have eQ : (Q : Int) = 𝓔 * ((x : Int) * x) := by rw [hQ, Int.natCast_mul, Int.natCast_mul]; rfl
    have hab' : (Q : Int) * a ≤ b := by rw [← Int.natCast_mul]; exact Int.ofNat_le.2 hab
    have ha' : 10000000000000 * ((Q : Int) * Q) ≤ a := by
      have := Int.ofNat_le.2 (by omega : 10000000000000 * (Q * Q) ≤ a)
      rw [Int.natCast_mul, Int.natCast_mul] at this
      exact this
    rw [eQ] at hab' ha'
    have xq : 500 * ((q : Int) * q) ≤ x := by
      have := Int.ofNat_le.2 (by omega : 500 * (q * q) ≤ x)
      rw [Int.natCast_mul, Int.natCast_mul] at this
      exact this
    obtain ⟨k, l, h⟩ := near.lower_sharp (x := x) (p := p) (q := q) (by omega) (by omega) (by omega) xq ha' hab' (by have := mul_self_nonneg (a : Int); omega) (by omega) (by omega) (by omega) (Int.natCast_nonneg p) q0
      (fun e => by
        rcases hr with ⟨_, h3, h4⟩ | ⟨h3, _⟩
        · refine ⟨by omega, ?_⟩
          have h4' := Int.ofNat_lt.2 h4
          push_cast at h4'
          exact h4'
        · omega)
      (fun e => by
        rcases hr with ⟨h3, _⟩ | ⟨_, h3⟩
        · omega
        · omega) n1'
    refine ⟨k, l, Int.le_trans (from_tri' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h) ?_⟩
    have := hD D
    omega
/-- **The exact values**: for all sufficiently large `m ≤ n` the 3-page crossing number of `K_{m,n}` is `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋ - gain m n`.
If `m` leaves the remainder 1 modulo 3, then `n ≤ (p / q) m²` is needed for a quotient `p / q` below `4 - 8 √2 / 3` (if `n` leaves the remainder 0 or 1) or below `4 / 9` (if `n` leaves the remainder 2). -/
theorem exact_below (p q : Nat) : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → m ≤ n →
    m % 3 ≠ 1 ∨ (q * n ≤ p * (m * m) ∧ ((n % 3 ≠ 2 ∧ p < q ∧ 72 * (p * q) < 16 * (q * q) + 9 * (p * p)) ∨ (n % 3 = 2 ∧ 9 * p < 4 * q))) → IsBookCrossingNumber m n 3 c →
      c + Ratio.gain m n = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨N1, h1⟩ := lower_below p q
  obtain ⟨N2, h2⟩ := Stable.exact_values_best 1
  refine ⟨N1 + N2 + 100, fun m n c hm hmn hn hc => ?_⟩
  by_cases e : m % 3 = 1
  · obtain ⟨hn, hr⟩ := hn.resolve_left fun g => g e
    refine Nat.le_antisymm (gain_le (by omega) hmn e hc) ?_
    obtain ⟨⟨D, hD⟩, _⟩ := hc
    obtain ⟨k, l, h⟩ := h1 m n (by omega) hmn hn hr e D
    -- `n` is not too large
    have k4 : n / 3 + m / 3 ≤ 2 * (m / 3 * (m / 3)) := by
      have h9 : 9 * p ≤ 4 * q ∧ 1 ≤ q := by
        have hr' : ((p : Int) < q ∧ 72 * ((p : Int) * q) < 16 * ((q : Int) * q) + 9 * ((p : Int) * p)) ∨ 9 * (p : Int) < 4 * q := by
          rcases hr with ⟨_, h3, h4⟩ | ⟨_, h3⟩
          · refine Or.inl ⟨by omega, ?_⟩
            have h4' := Int.ofNat_lt.2 h4
            push_cast at h4'
            exact h4'
          · exact Or.inr (by omega)
        have := quot_small (Int.natCast_nonneg p) hr'
        omega
      have k1 : q * (9 * n) ≤ q * (4 * (m * m)) := by
        have k2 := Nat.mul_le_mul_right (m * m) h9.1
        have e2 : q * (9 * n) = 9 * (q * n) := Nat.mul_left_comm _ _ _
        have e3 : 9 * p * (m * m) = 9 * (p * (m * m)) := Nat.mul_assoc _ _ _
        have e4 : 4 * q * (m * m) = 4 * (q * (m * m)) := Nat.mul_assoc _ _ _
        have e5 : q * (4 * (m * m)) = 4 * (q * (m * m)) := Nat.mul_left_comm _ _ _
        omega
      have k2 := Nat.le_of_mul_le_mul_left k1 h9.2
      obtain ⟨s, hs⟩ : ∃ s, s = m / 3 := ⟨_, rfl⟩
      have e6 : m = 3 * s + 1 := by omega
      have e7 : m * m = 9 * (s * s) + 6 * s + 1 := by rw [e6]; grind
      have k3 := Nat.mul_le_mul_right s (by omega : 30 ≤ s)
      rw [← hs]
      omega
    obtain ⟨k', l', k1', l1, h'⟩ := w_third (by omega) k4 k l
    have g := (gain_one (n := n) e).2 k' l' k1' l1
    have res : (((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) : Nat) : Int) ≤ ((c + Ratio.gain m n : Nat) : Int) := by
      rw [U_cast (by omega) (by omega), Int.natCast_add, ← hD]; omega
    exact_mod_cast res
  · rw [gain_other e]
    exact h2 m n c (by omega) hmn (fun h => absurd h e) hc
/-- the case `p / q = 1 / 5` -/
theorem exact_fifth : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → m ≤ n → m % 3 ≠ 1 ∨ 5 * n ≤ m * m → IsBookCrossingNumber m n 3 c → c + Ratio.gain m n = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨N, h⟩ := exact_below 1 5
  exact ⟨N, fun m n c hm hmn hn => h m n c hm hmn (hn.imp (fun g => g) fun g => ⟨by omega, by omega⟩)⟩
end BookCrossing.Stable
