import BookCrossing.Square.Range
import BookCrossing.Ratio.Four
import BookCrossing.Ratio.Beyond
/-!
# The number `gain m n`

For `m ≡ 1 (mod 3)`, `gain m n` is the largest one of the numbers `saving m n i k l` (`gain_one`). Let `U = ⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋`.

* `gain_upper`: the crossing number is at most `U - gain m n` for all `4 ≤ m ≤ n`
* `gain_exact`: it is equal to `U - gain m n` for all sufficiently large `m ≤ n`, if `m % 3 ≠ 1` or `n` is at most a certain multiple of `m²`
* `gain_beyond`: it is smaller for all sufficiently large `m` with `m % 3 = 1`, if `n` is larger than this multiple of `m²`
* `gain_threshold`: for which `n` the drawings with `i = 0` are the best ones
-/
namespace BookCrossing
open BookCrossing.Num BookCrossing.Ratio

/-- the largest one of the numbers `saving m n i k l` -/
theorem gain_one {m n : Nat} (hm : m % 3 = 1) (hn : 3 ≤ n) : (∃ i k l, i ≤ 2 ∧ (i = 0 → k ≤ m / 3 ∧ l ≤ m / 3) ∧ (i ≠ 0 → k ≤ n ∧ l ≤ n) ∧ (gain m n : Int) = saving m n i k l) ∧
    ∀ i k l, i ≤ 2 → (i = 0 → k ≤ m / 3 ∧ l ≤ m / 3) → k ≤ n → l ≤ n → saving m n i k l ≤ gain m n := by
  obtain ⟨r, hr⟩ : ∃ r : Nat → Nat, r = fun i => if i = 0 then m / 3 else n := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Nat → Int, F = fun i => maxUpTo (fun k => maxUpTo (fun l => saving m n i k l) (r i)) (r i) := ⟨_, rfl⟩
  have t1 : ∀ i k l, i ≤ 2 → k ≤ r i → l ≤ r i → saving m n i k l ≤ maxUpTo F 2 := fun i k l h k1 l1 =>
    Int.le_trans (le_top (fun l => saving m n i k l) _ l l1) (Int.le_trans (le_top (fun k => maxUpTo (fun l => saving m n i k l) (r i)) _ k k1) (by have := le_top F _ i h; rw [hF] at this ⊢; exact this))
  have g : (gain m n : Int) = maxUpTo F 2 := by
    unfold gain
    rw [ite_eq_left hm, hF, hr]
    refine Int.toNat_of_nonneg ?_
    have h := t1 0 0 0 (by decide) (Nat.zero_le _) (Nat.zero_le _)
    rw [saving_zero m n 0 0 hn, w_zero, hF, hr] at h; exact h
  rw [g]
  obtain ⟨i, i1, i2⟩ := top_eq F 2
  obtain ⟨k, k1, k2⟩ := top_eq (fun k => maxUpTo (fun l => saving m n i k l) (r i)) (r i)
  obtain ⟨l, l1, l2⟩ := top_eq (fun l => saving m n i k l) (r i)
  refine ⟨⟨i, k, l, i1, fun e => ?_, fun e => ?_, by rw [i2, hF]; exact k2.trans l2⟩, fun i k l h h0 k1 l1 => ?_⟩
  · rw [hr] at k1 l1; dsimp only at k1 l1; rw [ite_eq_left e] at k1 l1; exact ⟨k1, l1⟩
  · rw [hr] at k1 l1; dsimp only at k1 l1; rw [ite_eq_right e] at k1 l1; exact ⟨k1, l1⟩
  · refine t1 i k l h ?_ ?_ <;> (rw [hr]; dsimp only; split) <;> first | assumption | exact (h0 (by assumption)).1 | exact (h0 (by assumption)).2

/-- **The upper bound** for a single number `saving m n i k l` -/
theorem saving_bound {m n c i k l : Nat} (hm : m % 3 = 1) (h4 : 4 ≤ m) (hmn : m ≤ n) (hi : i ≤ 2) (h0 : i = 0 → k ≤ m / 3 ∧ l ≤ m / 3) (hc : IsBookCrossingNumber m n 3 c) :
    c + saving m n i k l ≤ (((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) : Nat) : Int) := by
  rcases (by omega : i = 0 ∨ 1 ≤ i) with rfl | h
  · obtain ⟨D, hD⟩ := upper_corners m n k l hm h4 (h0 rfl).1 (h0 rfl).2 hmn
    have := hc.2 D
    rw [saving_zero m n k l (by omega), U_cast (by omega) (by omega)]; omega
  · exact saving_upper hm h4 hmn h hi hc k l
/-- **The upper bound** for all `4 ≤ m ≤ n` -/
theorem gain_upper {m n c : Nat} (hm : 4 ≤ m) (hmn : m ≤ n) (hc : IsBookCrossingNumber m n 3 c) : c + gain m n ≤ (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  by_cases e : m % 3 = 1
  · obtain ⟨⟨i, k, l, i1, h0, _, g⟩, _⟩ := gain_one (n := n) e (by omega)
    have res := saving_bound e hm hmn i1 h0 hc
    rw [← g] at res
    exact_mod_cast res
  · exact Stable.upper_rest hm hmn e hc
/-- **The exact values** for all sufficiently large `m ≤ n`. If `m` leaves the remainder 1 modulo 3, then `n ≤ (p / q) m²` is needed, where `p / q` is smaller than `26 / 27`, `17 / 18` and `40 / 33` for `n ≡ 0, 1, 2 (mod 3)`. -/
theorem gain_exact (p q : Nat) : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → m ≤ n →
    m % 3 ≠ 1 ∨ (q * n ≤ p * (m * m) ∧ (n % 3 = 0 ∧ 27 * p < 26 * q ∨ n % 3 = 1 ∧ 18 * p < 17 * q ∨ n % 3 = 2 ∧ 33 * p < 40 * q)) → IsBookCrossingNumber m n 3 c →
    c + gain m n = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨N1, h1⟩ := Stable.lower_saving p q
  obtain ⟨N2, h2⟩ := Stable.exact_rest
  refine ⟨N1 + N2 + 4, fun m n c hm hmn hn hc => ?_⟩
  by_cases e : m % 3 = 1
  · refine Nat.le_antisymm (gain_upper (by omega) hmn hc) ?_
    obtain ⟨⟨D, hD⟩, _⟩ := hc
    obtain ⟨i, k, l, ⟨i1, i2, k1, l1⟩, h⟩ := h1 m n (by omega) hmn (hn.resolve_left fun g => g e) e D
    have g := (gain_one (n := n) e (by omega)).2 i k l i1 i2 (by omega) (by omega)
    refine Int.ofNat_le.1 ?_
    rw [U_cast (by omega) (by omega), Int.natCast_add, ← hD]; omega
  · exact h2 m n c (by omega) hmn e hc
/-- **Beyond the bound for `n` in `gain_exact`** the crossing number is smaller, since the drawings with a class of `⌊n / 3⌋ - 3` vertices are better. -/
theorem gain_beyond (p q : Nat) : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → m ≤ n → m % 3 = 1 →
    p * (m * m) ≤ q * n → n % 3 = 0 ∧ 26 * q < 27 * p ∨ n % 3 = 1 ∧ 17 * q < 18 * p ∨ n % 3 = 2 ∧ 40 * q < 33 * p → IsBookCrossingNumber m n 3 c →
    c + gain m n < (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨N0, h0⟩ := saving_above 1 2
  refine ⟨N0 + 9000 * q + 20, fun m n c hN hmn hm hn hr hc => ?_⟩
  obtain ⟨⟨i, k, l, i1, g0, g1, g⟩, top⟩ := gain_one (n := n) hm (by omega)
  refine Int.ofNat_lt.1 ?_
  rw [Int.natCast_add, g]
  have q1 : 1 ≤ q := by
    refine Nat.not_lt.1 fun h => ?_
    obtain rfl : q = 0 := by omega
    have := Nat.mul_le_mul (by omega : 1 ≤ p) (Nat.mul_le_mul (by omega : 1 ≤ m) (by omega : 1 ≤ m))
    omega
  rcases (by omega : i = 0 ∨ 1 ≤ i) with rfl | i0
  · have n2 : 1 * (m * m) ≤ 2 * n := by
      refine Nat.le_of_mul_le_mul_left (c := q) ?_ q1
      rw [Nat.one_mul]
      have := Nat.mul_le_mul_right (m * m) (by omega : q ≤ 2 * p)
      have e1 : 2 * p * (m * m) = 2 * (p * (m * m)) := Nat.mul_assoc _ _ _
      have e2 : q * (2 * n) = 2 * (q * n) := Nat.mul_left_comm _ _ _
      omega
    obtain ⟨k', l', u⟩ := h0 m n (by omega) hmn hm n2 (by omega) k l (g0 rfl).1 (g0 rfl).2
    have v := saving_bound (i := 1) (k := k') (l := l') hm (by omega) hmn (by decide) (fun h => absurd h (by decide)) hc
    omega
  · obtain ⟨a, ha⟩ : ∃ a, m = 3 * a + 1 := ⟨m / 3, by omega⟩
    obtain ⟨b, d, hd, hb⟩ : ∃ b d, d ≤ 2 ∧ n + d = 3 * b := ⟨(n + 2) / 3, 3 * ((n + 2) / 3) - n, by omega, by omega⟩
    have h1 : 3 * (p * (a * a)) ≤ q * b := by
      have e1 : p * (m * m) = 9 * (p * (a * a)) + 6 * (p * a) + p := by rw [ha]; grind
      have e2 := Nat.mul_le_mul_left q (by omega : n ≤ 3 * b)
      have e3 : q * (3 * b) = 3 * (q * b) := Nat.mul_left_comm _ _ _
      omega
    have h2 := Int.ofNat_le.2 h1
    push_cast at h2
    have key : ∀ t r : Int, r * q + 1 ≤ 3 * t * p → 0 ≤ t → (a : Int) * a ≤ q * (t * b - r * ((a : Int) * a)) := fun t r h3 h4 => by
      have k1 := Int.mul_le_mul_of_nonneg_right h3 (mul_self_nonneg (a : Int))
      have k2 := Int.mul_le_mul_of_nonneg_left h2 h4
      grind
    refine beyond_saving (q := q) ha hb hd i0 i1 q1 (by omega) ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ (fun k' l' k1 l1 => ?_) (g1 (by omega)).1 (g1 (by omega)).2 hc
    · exact key 9 26 (by omega) (by decide)
    · exact key 11 40 (by omega) (by decide)
    · exact key 6 17 (by omega) (by decide)
    · rw [← g]; exact top i k' l' i1 (fun h => absurd h (by omega)) k1 l1

/-- **The threshold.** Below it, a drawing with `i = 0` is optimal, and above it no drawing with `i = 0` is. -/
theorem gain_threshold (p q : Nat) : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → m ≤ n → m % 3 = 1 → IsBookCrossingNumber m n 3 c →
    (q * n ≤ p * (m * m) → (n % 3 ≠ 2 ∧ p < q ∧ 72 * (p * q) < 16 * (q * q) + 9 * (p * p)) ∨ (n % 3 = 2 ∧ 9 * p < 4 * q) →
      ∃ k l : Nat, k ≤ m / 3 ∧ l ≤ m / 3 ∧ c + saving m n 0 k l = ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) : Nat)) ∧
    (p * (m * m) ≤ q * n → (n % 3 ≠ 2 ∧ 16 * (q * q) + 9 * (p * p) < 72 * (p * q)) ∨ (n % 3 = 2 ∧ 4 * q < 9 * p) →
      ∀ k l : Nat, k ≤ m / 3 → l ≤ m / 3 → c + saving m n 0 k l < ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) : Nat)) := by
  obtain ⟨N1, h1⟩ := Stable.lower_saving 7 8
  obtain ⟨N2, h2⟩ := saving_below p q
  obtain ⟨N3, h3⟩ := saving_above p q
  refine ⟨N1 + N2 + N3 + 4, fun m n c hN hmn hm hc => ⟨fun hn hr => ?_, fun hn hr k l hk hl => ?_⟩⟩
  · obtain ⟨⟨D, hD⟩, _⟩ := id hc
    have n7 : 8 * n ≤ 7 * (m * m) := by
      have q1 : 8 * p ≤ 7 * q ∧ 1 ≤ q := by
        rcases hr with ⟨_, r1, r2⟩ | ⟨_, r⟩
        · refine ⟨Nat.not_lt.1 fun g => ?_, by omega⟩
          have k1 := Nat.mul_le_mul_right p (by omega : 7 * q ≤ 8 * p)
          have k2 := Nat.mul_le_mul_left q (by omega : 7 * q ≤ 8 * p)
          have k3 := Nat.mul_le_mul_right p (by omega : p ≤ q)
          have e1 : 7 * q * p = 7 * (p * q) := by grind
          have e2 : 8 * p * p = 8 * (p * p) := Nat.mul_assoc _ _ _
          have e3 : q * (7 * q) = 7 * (q * q) := Nat.mul_left_comm _ _ _
          have e4 : q * (8 * p) = 8 * (p * q) := by grind
          have e5 : q * p = p * q := Nat.mul_comm _ _
          omega
        · omega
      refine Nat.le_of_mul_le_mul_left (c := q) ?_ q1.2
      have k1 := Nat.mul_le_mul_right (m * m) q1.1
      have e1 : q * (8 * n) = 8 * (q * n) := Nat.mul_left_comm _ _ _
      have e2 : q * (7 * (m * m)) = 7 * q * (m * m) := by grind
      have e3 : 8 * p * (m * m) = 8 * (p * (m * m)) := Nat.mul_assoc _ _ _
      omega
    obtain ⟨i, k, l, ⟨i1, i2, _, _⟩, h⟩ := h1 m n (by omega) hmn ⟨n7, by omega⟩ hm D
    rw [hD, ← U_cast (by omega) (by omega)] at h
    obtain ⟨k', l', k1, l1, g⟩ : ∃ k' l', k' ≤ m / 3 ∧ l' ≤ m / 3 ∧ saving m n i k l ≤ saving m n 0 k' l' := by
      rcases (by omega : i = 0 ∨ 1 ≤ i) with rfl | f
      · exact ⟨k, l, (i2 rfl).1, (i2 rfl).2, Int.le_refl _⟩
      · exact h2 m n (by omega) hmn hm hn hr i k l f i1
    have u := saving_bound (i := 0) hm (by omega) hmn (by decide) (fun _ => ⟨k1, l1⟩) hc
    exact ⟨k', l', k1, l1, by omega⟩
  · obtain ⟨k', l', g⟩ := h3 m n (by omega) hmn hm hn hr k l hk hl
    have u := saving_bound (i := 1) (k := k') (l := l') hm (by omega) hmn (by decide) (fun h => absurd h (by decide)) hc
    omega
end BookCrossing
