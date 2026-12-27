import BookCrossing.Ratio.Final
import BookCrossing.One.Order
/-!
# For `m = 3 a + 1` and `n ≥ m²` the drawings behind `gain m n` are not optimal

If `n ≥ m²`, then `w m n k l` is largest for `k = l = a` among all `k, l ≤ a`, and the drawing with `k = l = a + 1` has fewer crossings. So the condition on `n` in the theorem on the exact values cannot be dropped.
-/
namespace BookCrossing.Ratio
open BookCrossing BookCrossing.Check BookCrossing.Num BookCrossing.Blocks

/-- the largest value of `w m n k l` for `k, l ≤ a` (here `s` and `t` are 0 or 1) -/
theorem corner_max {a b k l s t x : Int} (hk : 0 ≤ k) (hka : k ≤ a) (hl : 0 ≤ l) (hla : l ≤ a) (hs : 0 ≤ s) (ht : 0 ≤ t) (hb : 3 * (a * a) + 2 * a ≤ b)
    (hx : 2 * x ≤ a * a - a) : 2 * ((b * k - a * (k * k - s * k)) + (b * l - a * (l * l - t * l)) - k * l + x) ≤ 4 * (a * b) - 4 * (a * (a * a)) + 2 * ((s + t) * (a * a)) - a * a - a := by
  obtain ⟨u, rfl⟩ : ∃ u, k = a - u := ⟨a - k, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, l = a - v := ⟨a - l, by omega⟩
  have h1 := Int.mul_le_mul_of_nonneg_left hb (by omega : 0 ≤ u + v)
  have h2 := Int.mul_nonneg (by omega : 0 ≤ a) (mul_self_nonneg u)
  have h3 := Int.mul_nonneg (by omega : 0 ≤ a) (mul_self_nonneg v)
  have h4 := Int.mul_nonneg (by omega : 0 ≤ u) (by omega : 0 ≤ v)
  have h5 := Int.mul_nonneg (Int.mul_nonneg hs (by omega : 0 ≤ a)) (by omega : 0 ≤ u)
  have h6 := Int.mul_nonneg (Int.mul_nonneg ht (by omega : 0 ≤ a)) (by omega : 0 ≤ v)
  have h7 := Int.mul_nonneg (by omega : 0 ≤ u + v) (mul_self_nonneg a)
  have h8 := Int.mul_nonneg (by omega : 0 ≤ u + v) (by omega : 0 ≤ a)
  grind

theorem bonus_max {e k a : Nat} (h : k ≤ a) : 2 * (bonus e k : Int) ≤ (a : Int) * a - a := by
  refine Int.le_trans (bonus_le e k) ?_
  obtain ⟨u, rfl⟩ : ∃ u, a = k + u := ⟨a - k, by omega⟩
  have h1 : (0 : Int) ≤ (k : Int) * u := Int.mul_nonneg (by omega) (by omega)
  have h2 : (u : Int) ≤ (u : Int) * u := by exact_mod_cast Nat.le_mul_self u
  push_cast; grind

/-- the sizes `b`, `b + s`, `b + t` of the three classes of the second part, and the bound for `w` -/
theorem classes {d n k l : Nat} (hb : 3 * ((d + 1) * (d + 1)) + 2 * (d + 1) ≤ n / 3) (hk : k ≤ d + 1) (hl : l ≤ d + 1) : ∃ s t : Nat, s ≤ 1 ∧ t ≤ 1 ∧ n = n / 3 + (n / 3 + s) + (n / 3 + t) ∧
    (n - 1) * (n - 2) / 6 = tri (n / 3) + tri (n / 3 + s) + tri (n / 3 + t) ∧
    2 * w (3 * d + 4) n k l ≤ 4 * (((d + 1 : Nat) : Int) * (n / 3 : Nat)) - 4 * (((d + 1 : Nat) : Int) * (((d + 1 : Nat) : Int) * (d + 1 : Nat))) + 2 * (((s : Int) + t) * (((d + 1 : Nat) : Int) * (d + 1 : Nat))) - ((d + 1 : Nat) : Int) * (d + 1 : Nat) - (d + 1 : Nat) := by
  have ea : (3 * d + 4) / 3 = d + 1 := by omega
  obtain ⟨q, hq⟩ : ∃ q, n / 3 = q + 1 := ⟨n / 3 - 1, by omega⟩
  have hb' : 3 * (((d + 1 : Nat) : Int) * (d + 1 : Nat)) + 2 * (d + 1 : Nat) ≤ (n / 3 : Nat) := by exact_mod_cast hb
  have t0 := tri_two (q + 1)
  have t1 := tri_two (q + 1 + 1)
  have key : ∀ (s t : Nat) (e e' : Nat), 2 * (((n / 3 : Nat) : Int) * k - (d + 1 : Nat) * (k * k - (s : Int) * k) + ((n / 3 : Nat) * l - (d + 1 : Nat) * (l * l - (t : Int) * l)) - k * l + (max (bonus e k) (bonus e' l) : Nat)) ≤
      4 * (((d + 1 : Nat) : Int) * (n / 3 : Nat)) - 4 * (((d + 1 : Nat) : Int) * (((d + 1 : Nat) : Int) * (d + 1 : Nat))) + 2 * (((s : Int) + t) * (((d + 1 : Nat) : Int) * (d + 1 : Nat))) - ((d + 1 : Nat) : Int) * (d + 1 : Nat) - (d + 1 : Nat) := fun s t e e' => by
    refine corner_max (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hb' ?_
    have h1 := bonus_max (e := e) hk
    have h2 := bonus_max (e := e') hl
    rcases Nat.le_total (bonus e k) (bonus e' l) with g | g
    · rw [Nat.max_eq_right g]; exact h2
    · rw [Nat.max_eq_left g]; exact h1
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with r | r | r
  · refine ⟨0, 0, by omega, by omega, by omega, ?_, ?_⟩
    · have e1 : n - 1 = 3 * q + 2 := by omega
      have e2 : n - 2 = 3 * q + 1 := by omega
      have : (3 * q + 2) * (3 * q + 1) = 18 * tri (q + 1) + 2 := by generalize tri (q + 1) = s at *; grind
      rw [e1, e2, this, hq]; simp only [Nat.add_zero]; omega
    · refine Int.le_trans (Int.le_of_eq ?_) (key 0 0 0 0)
      unfold w; dsimp only
      rw [ea, ite_eq_left r]
      generalize ((max (bonus 0 k) (bonus 0 l) : Nat) : Int) = x
      grind
  · refine ⟨1, 0, by omega, by omega, by omega, ?_, ?_⟩
    · have e1 : n - 1 = 3 * q + 3 := by omega
      have e2 : n - 2 = 3 * q + 2 := by omega
      have : (3 * q + 3) * (3 * q + 2) = 12 * tri (q + 1) + 6 * tri (q + 1 + 1) := by generalize tri (q + 1) = s at *; generalize tri (q + 1 + 1) = s' at *; grind
      rw [e1, e2, this, hq]; simp only [Nat.add_zero]; omega
    · refine Int.le_trans (Int.le_of_eq ?_) (key 1 0 1 0)
      unfold w; dsimp only
      rw [ea, ite_eq_right (by omega), ite_eq_left r]
      generalize ((max (bonus 1 k) (bonus 0 l) : Nat) : Int) = x
      grind
  · refine ⟨1, 1, by omega, by omega, by omega, ?_, ?_⟩
    · have e1 : n - 1 = 3 * q + 4 := by omega
      have e2 : n - 2 = 3 * q + 3 := by omega
      have : (3 * q + 4) * (3 * q + 3) = 6 * tri (q + 1) + 12 * tri (q + 1 + 1) := by generalize tri (q + 1) = s at *; generalize tri (q + 1 + 1) = s' at *; grind
      rw [e1, e2, this, hq]; omega
    · refine Int.le_trans (Int.le_of_eq ?_) (key 1 1 1 1)
      unfold w; dsimp only
      rw [ea, ite_eq_right (by omega), ite_eq_right (by omega)]
      generalize ((max (bonus 1 k) (bonus 1 l) : Nat) : Int) = x
      grind

/-- Let `m ≥ 4` leave the remainder 1 modulo 3, and let `n ≥ m²`. Then the 3-page crossing number of `K_{m,n}` is smaller than `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋ - gain m n`. -/
theorem beyond {m n c : Nat} (h3 : m % 3 = 1) (hm : 4 ≤ m) (hn : m * m ≤ n) (hc : IsBookCrossingNumber m n 3 c) :
    c + gain m n < (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = 3 * d + 4 := ⟨m / 3 - 1, by omega⟩
  have e6 : (3 * d + 4 - 1) * (3 * d + 4 - 2) / 6 = One.c d := by
    have h1 := One.c_eq d
    have e1 : 3 * d + 4 - 1 = 3 * (d + 1) := by omega
    have e2 : 3 * d + 4 - 2 = 3 * (d + 1) - 1 := by omega
    have : (3 * d + 4 - 1) * (3 * d + 4 - 2) = 6 * One.c d := by rw [e1, e2, Nat.mul_assoc, ← h1]; omega
    rw [this]; omega
  have ea : (3 * d + 4) / 3 = d + 1 := by omega
  have hb : 3 * ((d + 1) * (d + 1)) + 2 * (d + 1) ≤ n / 3 := by
    have : (3 * d + 4) * (3 * d + 4) = 9 * ((d + 1) * (d + 1)) + 6 * (d + 1) + 1 := by grind
    omega
  obtain ⟨⟨k, l, hk, hl, hg⟩, _⟩ := gain_one (n := n) h3
  rw [ea] at hk hl
  obtain ⟨s, t, hs, ht, hn3, hu, hw⟩ := classes hb hk hl
  rw [← hg] at hw
  rw [e6, hu]
  generalize hgg : gain (3 * d + 4) n = g at *
  generalize n / 3 = b at *
  -- the drawing with `d + 2` wrong edges at both corners
  have hdb : d + 2 ≤ b := by have := Nat.le_mul_self (d + 1); omega
  obtain ⟨p, hp⟩ : ∃ p, b + s = p + (d + 2) := ⟨b + s - (d + 2), by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, b + t = q + (d + 2) := ⟨b + t - (d + 2), by omega⟩
  have e := One.crossings_pair d b p (d + 2) q (by omega)
  have hn' : n = b + p + (d + 2) + (d + 2) + q := by omega
  subst hn'
  have h1 := hc.2 ((One.plan d (One.mult b p (d + 2) (d + 2) q)).drawing (b + p + (d + 2) + (d + 2) + q))
  generalize crossings ((One.plan d (One.mult b p (d + 2) (d + 2) q)).drawing (b + p + (d + 2) + (d + 2) + q)) = x at *
  rw [hp, hq]
  generalize One.c d * (tri b + tri (p + (d + 2)) + tri (q + (d + 2))) = u at *
  have hpq : p + q + 2 * (d + 2) = 2 * b + s + t := by omega
  have goal : 2 * (((c : Nat) : Int) + g) < 2 * ((u : Nat) : Int) := by
    have h2 : (c : Int) ≤ x := by exact_mod_cast h1
    have e' : (x : Int) + (d + 1) * ((d + 2) * (p + q)) = u + 2 * d * ((d + 2) * b) + (d + 2) * (d + 2) := by exact_mod_cast e
    have hpq' : (p : Int) + q = 2 * b + s + t - 2 * (d + 2) := by omega
    have hb' : 3 * (((d : Int) + 1) * (d + 1)) + 2 * (d + 1) ≤ b := by exact_mod_cast hb
    rw [hpq'] at e'
    push_cast at hw
    obtain ⟨A, hA⟩ : ∃ A : Int, A = d + 1 := ⟨_, rfl⟩
    have hd : (d : Int) = A - 1 := by omega
    have hA1 : 1 ≤ A := by omega
    rw [hd] at e' hw hb'
    have p1 : 0 ≤ ((s : Int) + t) * A := Int.mul_nonneg (by omega) (by omega)
    have p2 : A ≤ A * A := by have := Int.mul_le_mul_of_nonneg_left hA1 (by omega : 0 ≤ A); omega
    have q1 : (x : Int) = u - 2 * (A * b) - 2 * b + (2 * (A * (A * A)) + 5 * (A * A) + 4 * A + 1) - ((s + t) * (A * A) + (s + t) * A) := by grind
    have q2 : 2 * (g : Int) ≤ 4 * (A * b) - 4 * (A * (A * A)) + 2 * ((s + t) * (A * A)) - A * A - A := by grind
    have q3 : 3 * (A * A) + 2 * A ≤ b := by grind
    omega
  omega
end BookCrossing.Ratio
