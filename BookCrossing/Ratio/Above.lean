import BookCrossing.Ratio.Shifted
import BookCrossing.Ratio.Beyond
/-!
# For `m = 3 a + 1` and `n ≥ δ m²` the drawings behind `gain m n` are not optimal

This holds for all large `m` if `δ > 4 - 8 √2 / 3 = 0.2287…` and `n` does not leave the remainder 2 modulo 3 (`above`), and if `δ > 4 / 9` and `n` leaves the remainder 2 (`above_two`).
For `n ≥ m²` this is the theorem `beyond`, for smaller `n` the drawings from `Ratio/Shifted.lean` are better.
-/
namespace BookCrossing.Ratio
open BookCrossing BookCrossing.Check BookCrossing.Num BookCrossing.Blocks

/-- a quadratic function of an integer `x` -/
theorem parabola {x c d B j : Int} (hc : 0 ≤ c) (hB : c ≤ B) (hj : 0 ≤ j) (hd : 0 ≤ d) (h : B ≤ (j + 1) * d) : 0 ≤ d * (x * x) - c * x + j * B := by
  have jB : 0 ≤ j * B := Int.mul_nonneg hj (by omega)
  rcases (by omega : x ≤ 0 ∨ (1 ≤ x ∧ x ≤ j) ∨ j + 1 ≤ x) with g | ⟨g1, g2⟩ | g
  · have h1 := Int.mul_nonneg hd (mul_self_nonneg x)
    have h2 := Int.mul_nonneg hc (by omega : 0 ≤ -x)
    grind
  · have h1 := Int.mul_nonneg hd (mul_self_nonneg x)
    have h2 := Int.mul_nonneg (by omega : 0 ≤ B - c) (by omega : 0 ≤ x)
    have h3 := Int.mul_nonneg (by omega : 0 ≤ B) (by omega : 0 ≤ j - x)
    grind
  · have h1 := Int.mul_nonneg hd (by omega : 0 ≤ x - (j + 1))
    have h2 := Int.mul_nonneg (by grind : 0 ≤ d * x - c) (by omega : 0 ≤ x)
    grind
/-- the best number `N` of vertices with a further wrong edge -/
theorem best_N {s N j : Int} (h : s = 2 * N + j ∨ s = 2 * N + j + 1) : (s - j) * (s - j) - 1 ≤ 4 * (s * N - N * N - j * N) := by
  rcases h with rfl | rfl <;> grind

/-! ### Comparison of the savings, where `s = ⌊A / (2 a + 1)⌋` and `A = ⌊n / 3⌋` -/
/-- if `n` leaves the remainder 0 (`e = e' = 0`) or 1 (`e + e' = 1`) -/
theorem better {a A s r S k l t e e' : Int} (ha : 6 ≤ a) (hs : 2 ≤ s) (hs2 : s ≤ 2 * a) (hr : 0 ≤ r) (hr2 : r ≤ 2 * a) (hA : A = (2 * a + 1) * s + r) (he : e = 0 ∨ e = 1) (he' : e' = 0 ∨ e' = 1)
    (hF : 160 * a ≤ 12 * (a * s) - s * s - 4 * (a * a)) (hS : (s - 2) * (s - 2) - 1 ≤ 4 * S) (ht : 2 * t ≤ k * k - k) :
    A * (k + l) - a * (k * k + l * l) - k * l + a * (e * k + e' * l) + t < A * (s + s) - a * (s * s + s * s) - s * s + a * ((1 + e + e') * s) + (a - 1) * (s + s) + S - (a * a + a - 1) := by
  obtain ⟨x, rfl⟩ : ∃ x, k = s + x := ⟨k - s, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, l = s + y := ⟨l - s, by omega⟩
  have b1 : ∀ e : Int, e = 0 ∨ e = 1 → 0 ≤ a * e ∧ a * e ≤ a := by rintro _ (rfl | rfl) <;> omega
  have h1 := parabola (x := x) (c := 4 * r + 4 * (a * e) + 4 * s - 2) (d := 4 * a - 4) (B := 20 * a) (j := 5) (by have := b1 e he; omega) (by have := b1 e he; omega) (by omega) (by omega) (by omega)
  have h2 := parabola (x := y) (c := 4 * r + 4 * (a * e')) (d := 4 * a - 2) (B := 12 * a) (j := 3) (by have := b1 e' he'; omega) (by have := b1 e' he'; omega) (by omega) (by omega) (by omega)
  have h3 := mul_self_nonneg (x + y)
  clear b1 he he'
  subst hA
  grind
/-- if `n` leaves the remainder 2 -/
theorem better_two {a A s r S k l t : Int} (ha : 4 ≤ a) (hs : 2 ≤ s) (hs2 : s ≤ 2 * a) (hr : 0 ≤ r) (hr2 : r ≤ 2 * a) (hA : A = (2 * a + 1) * s + r) (hF : 2 * a + 32 ≤ 3 * s)
    (hS : (s - 2) * (s - 2) - 1 ≤ 4 * S) (ht : 4 * t ≤ (k - 1) * (k - 1)) :
    A * (k + l) - a * (k * k + l * l) - k * l + a * (k + l) + t < A * (s + s) - a * (s * s + s * s) - s * s + a * (3 * s) + (a - 1) * (s + s) + S - 2 * (a * a + a - 1) := by
  obtain ⟨x, rfl⟩ : ∃ x, k = s + x := ⟨k - s, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, l = s + y := ⟨l - s, by omega⟩
  have h1 := parabola (x := x) (c := 4 * r + 4 * a + 2 * s - 2) (d := 4 * a - 3) (B := 16 * a) (j := 4) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h2 := parabola (x := y) (c := 4 * r + 4 * a) (d := 4 * a - 2) (B := 12 * a) (j := 3) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h3 := mul_self_nonneg (x + y)
  have h4 := Int.mul_le_mul_of_nonneg_left hF (by omega : 0 ≤ 4 * a)
  subst hA
  grind

/-! ### The conditions on `n` in terms of `a = ⌊m / 3⌋` and `A = ⌊n / 3⌋` -/
theorem threshold_core {p q a A s r : Int} (hq : 0 ≤ q) (h : 16 * (q * q) + 9 * (p * p) + 1 ≤ 72 * (p * q)) (ha : 1 ≤ a) (haq : 736 * (q * q) ≤ a) (h1 : 3 * (p * (a * a)) ≤ q * A)
    (h2 : A ≤ 3 * (a * a) + 2 * a) (hs : 0 ≤ s) (hs2 : s ≤ 2 * a) (hr : 0 ≤ r) (hr2 : r ≤ 2 * a) (hA : A = (2 * a + 1) * s + r) : 160 * a ≤ 12 * (a * s) - s * s - 4 * (a * a) := by
  have q1 : 1 ≤ q := by
    rcases (by omega : q = 0 ∨ 1 ≤ q) with g | g
    · have := mul_self_nonneg p
      subst g; omega
    · exact g
  have a2 : a ≤ a * a := by have := Int.mul_le_mul_of_nonneg_left ha (by omega : 0 ≤ a); omega
  have a0 : 0 ≤ a * a := by omega
  -- `q² (24 a² A - 16 a⁴ - A²) ≥ a⁴`
  have low : a * a * (a * a) ≤ q * q * (24 * (a * a * A) - 16 * (a * a * (a * a)) - A * A) := by
    obtain ⟨u, hu⟩ : ∃ u, q * A = 3 * (p * (a * a)) + u := ⟨q * A - 3 * (p * (a * a)), by omega⟩
    have e1 := Int.mul_le_mul_of_nonneg_left h2 hq
    have e2 := Int.mul_le_mul_of_nonneg_left a2 hq
    have e3 := Int.mul_nonneg hq a0
    have e4 : 0 ≤ 24 * (q * (a * a)) - 6 * (p * (a * a)) - u := by
      have : q * (3 * (a * a) + 2 * a) = 3 * (q * (a * a)) + 2 * (q * a) := by grind
      omega
    have e5 := Int.mul_nonneg (by omega : 0 ≤ u) e4
    have e6 := Int.mul_le_mul_of_nonneg_right h (Int.mul_nonneg a0 a0)
    have e7 : q * q * (24 * (a * a * A) - 16 * (a * a * (a * a)) - A * A) = 24 * (q * (a * a) * (q * A)) - 16 * (q * q * (a * a * (a * a))) - q * A * (q * A) := by grind
    rw [e7, hu]
    clear e7 hu e1 e2 e3 e4 h1 h2 hA h haq
    generalize a * a = b at *
    grind
  -- `24 a² A - 16 a⁴ - A² ≤ 4 a² (12 a s - s² - 4 a²) + 96 a³`
  refine Int.not_lt.mp fun hF => ?_
  have f1 := Int.mul_nonneg a0 (by omega : 0 ≤ 4 * a - (s + r))
  have f2 := Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ a) hs) (by omega : 0 ≤ s + r)
  have f3 := mul_self_nonneg (s + r)
  have f4 := Int.mul_nonneg a0 (by omega : 0 ≤ 160 * a - 1 - (12 * (a * s) - s * s - 4 * (a * a)))
  have up : 24 * (a * a * A) - 16 * (a * a * (a * a)) - A * A ≤ 736 * (a * a * a) - 4 * (a * a) := by subst hA; grind
  have q2 := Int.mul_pos (by omega : 0 < q) (by omega : 0 < q)
  have g1 := Int.le_trans low (Int.mul_le_mul_of_nonneg_left up (Int.le_of_lt q2))
  have g2 := Int.mul_le_mul_of_nonneg_right haq (Int.mul_nonneg a0 (by omega : 0 ≤ a))
  have g3 := Int.mul_pos q2 (by omega : 0 < a * a)
  grind
theorem threshold_two {p q a A s r : Int} (hq : 1 ≤ q) (h : 4 * q + 1 ≤ 9 * p) (haq : 104 * q ≤ a) (h1 : 9 * (p * (a * a)) ≤ q * (3 * A + 2)) (hr2 : r ≤ 2 * a)
    (hA : A = (2 * a + 1) * s + r) : 2 * a + 32 ≤ 3 * s := by
  refine Int.not_lt.mp fun hF => ?_
  have e1 := Int.mul_le_mul_of_nonneg_left (by omega : 3 * s ≤ 2 * a + 31) (by omega : 0 ≤ 2 * a + 1)
  have e2 : 3 * A + 2 ≤ 4 * (a * a) + 70 * a + 33 := by subst hA; grind
  have e3 := Int.mul_le_mul_of_nonneg_left e2 (by omega : 0 ≤ q)
  have e4 := Int.mul_le_mul_of_nonneg_right h (mul_self_nonneg a)
  have e5 := Int.mul_le_mul_of_nonneg_right haq (by omega : 0 ≤ a)
  have e6 := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ a) (by omega : 0 ≤ q)
  grind

/-! ### The theorems -/
theorem U_eq (a n : Nat) (hn : 2 ≤ n) (ha : 1 ≤ a) : (((3 * a + 1 - 1) * (3 * a + 1 - 2) / 6 * ((n - 1) * (n - 2) / 6) : Nat) : Int) = (3 * tri a + a) * (3 * tri (n / 3) + (n % 3 : Nat) * (n / 3 : Nat)) := by
  have ta : 2 * (tri a : Int) + a = a * a := by exact_mod_cast tri_two a
  have tA : 2 * (tri (n / 3) : Int) + (n / 3 : Nat) = (n / 3 : Nat) * (n / 3 : Nat) := by exact_mod_cast tri_two (n / 3)
  have ma : ((3 * a + 1 : Nat) : Int) = 3 * a + 1 := by push_cast; rfl
  rw [U_cast (by omega) hn, ma, half_tri _ _ ta]
  congr 1
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with r | r | r
  · have mA : (n : Int) = 3 * (n / 3 : Nat) := by omega
    rw [r]; generalize n / 3 = A at *; rw [mA, half_tri0 _ _ tA]; simp
  · have mA : (n : Int) = 3 * (n / 3 : Nat) + 1 := by omega
    rw [r]; generalize n / 3 = A at *; rw [mA, half_tri _ _ tA]; simp
  · have mA : (n : Int) = 3 * (n / 3 : Nat) + 2 := by omega
    rw [r]; generalize n / 3 = A at *; rw [mA, half_tri2 _ _ tA]; simp
/-- a drawing that saves more than all `w m n k l` -/
theorem lt_of_saving {a n c : Nat} (ha : 1 ≤ a) (hn : 2 ≤ n) (hc : IsBookCrossingNumber (3 * a + 1) n 3 c) {S : Int}
    (hD : ∃ D : BookDrawing (3 * a + 1) n 3, (crossings D : Int) = (3 * tri a + a) * (3 * tri (n / 3) + (n % 3 : Nat) * (n / 3 : Nat)) - S) (hS : ∀ k l, w (3 * a + 1) n k l < S) :
    c + gain (3 * a + 1) n < (3 * a + 1 - 1) * (3 * a + 1 - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨D, hD⟩ := hD
  obtain ⟨⟨k, l, _, _, hg⟩, _⟩ := gain_one (m := 3 * a + 1) (n := n) (by omega)
  have h1 := hS k l
  have h2 : (c : Int) ≤ crossings D := by exact_mod_cast hc.2 D
  have res : ((c + gain (3 * a + 1) n : Nat) : Int) < (((3 * a + 1 - 1) * (3 * a + 1 - 2) / 6 * ((n - 1) * (n - 2) / 6) : Nat) : Int) := by
    rw [U_eq a n hn ha, Int.natCast_add]; omega
  exact_mod_cast res

theorem bonus_four (k : Nat) : 4 * (bonus 1 k : Int) ≤ (k - 1) * (k - 1) := by
  unfold bonus
  rw [ite_eq_right (by decide)]
  rcases k with _ | k
  · decide
  · rw [Nat.add_sub_cancel]
    have h1 : 4 * ((k * k / 4 : Nat) : Int) ≤ (k * k : Nat) := by omega
    push_cast at h1 ⊢
    grind
theorem tri_zero : tri 0 = 0 := rfl
theorem tri_pair : tri 2 = 1 := rfl
theorem class_cost {a : Nat} (ha : 1 ≤ a) : (3 * tri a + a : Int) = a * a + a - 1 + tri (a - 1) := by
  have h1 := Shifted.tri_int a
  have h2 := Shifted.tri_int (a - 1)
  have h3 : ((a - 1 : Nat) : Int) = a - 1 := by omega
  rw [h3] at h2
  grind

/-- Let `p / q > 4 - 8 √2 / 3 = 0.2287…`, that is `16 q² + 9 p² < 72 p q` for `p / q ≤ 1`. For all large `m` with remainder 1 modulo 3 and all `n ≥ (p / q) m²` with remainder 0 or 1, the 3-page crossing
number of `K_{m,n}` is smaller than `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋ - gain m n`. -/
theorem above {p q : Nat} (h : 16 * (q * q) + 9 * (p * p) < 72 * (p * q)) : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → m % 3 = 1 → n % 3 ≠ 2 → p * (m * m) ≤ q * n → IsBookCrossingNumber m n 3 c →
    c + gain m n < (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  refine ⟨2208 * (q * q) + 20, fun m n c hN hm hn hpq hc => ?_⟩
  rcases Nat.lt_or_ge n (m * m) with hnm | hnm
  case inr => exact beyond hm (by omega) hnm hc
  obtain ⟨a, rfl⟩ : ∃ a, m = 3 * a + 1 := ⟨m / 3, by omega⟩
  have ha : (3 * a + 1) / 3 = a := by omega
  have e1 : (3 * a + 1) * (3 * a + 1) = 9 * (a * a) + 6 * a + 1 := by grind
  rw [e1] at hnm hpq
  have hq := Nat.le_mul_self q
  have p1 : 1 ≤ p := by
    rcases Nat.eq_zero_or_pos p with g | g
    · subst g; simp at h
    · exact g
  obtain ⟨A, hA⟩ : ∃ A, A = n / 3 := ⟨_, rfl⟩
  have h2 : A ≤ 3 * (a * a) + 2 * a := by omega
  have h1 : 3 * (p * (a * a)) ≤ q * A := by
    have e2 : p * (9 * (a * a) + 6 * a + 1) = 9 * (p * (a * a)) + p * (6 * a + 1) := by grind
    have e3 := Nat.mul_le_mul_left q (by omega : n ≤ 3 * A + 1)
    have e4 : q * (3 * A + 1) = 3 * (q * A) + q := by grind
    have e5 := Nat.mul_le_mul_right (6 * a + 1) p1
    omega
  -- `A = (2 a + 1) s + r`
  have hr := Nat.mod_lt A (by omega : 0 < 2 * a + 1)
  have hsr := Nat.div_add_mod A (2 * a + 1)
  generalize A / (2 * a + 1) = s at *
  generalize A % (2 * a + 1) = r at *
  have hs2 : s ≤ 2 * a := by
    rcases Nat.lt_or_ge (2 * a) s with g | g
    · exfalso
      have := Nat.mul_le_mul_left (2 * a + 1) g
      have e : (2 * a + 1) * (2 * a).succ = 4 * (a * a) + 4 * a + 1 := by grind
      omega
    · exact g
  have hAs : (A : Int) = (2 * a + 1) * s + r := by exact_mod_cast hsr.symm
  have hF := threshold_core (p := p) (q := q) (a := a) (A := A) (s := s) (r := r) (by omega) (by exact_mod_cast h) (by omega) (by omega) (by exact_mod_cast h1) (by exact_mod_cast h2)
    (by omega) (by omega) (by omega) (by omega) hAs
  have hs : 2 ≤ s := by
    rcases Nat.lt_or_ge s 2 with g | g
    · have h3 := mul_self_nonneg (a : Int)
      have h4 := mul_self_nonneg (s : Int)
      have h5 : (a : Int) * s ≤ a * 1 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · exact g
  have hsA : 3 * s ≤ A := by have := Nat.mul_le_mul_right s (by omega : 3 ≤ 2 * a + 1); omega
  obtain ⟨N, hz⟩ : ∃ N, s = 2 * N + 2 ∨ s = 2 * N + 3 := ⟨(s - 2) / 2, by omega⟩
  have hz' := best_N (s := s) (N := N) (j := 2) (by omega)
  have hcost := class_cost (a := a) (by omega)
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1) with hr3 | hr3
  · refine lt_of_saving (by omega) (by omega) hc (S := A * (s + s) - a * (s * s + s * s) - s * s + a * ((1 + 0 + 0) * s) + (a - 1) * (s + s) + (s * N - N * N - N) - (a * a + a - 1)) ?_ fun k l => ?_
    · obtain ⟨D, hD⟩ := Shifted.exists_drawing (n := n) a A 1 0 s s N (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨D, hD.trans ?_⟩
      rw [hr3, ← hA, hcost, tri_one, tri_zero]
      push_cast
      grind
    · unfold w; dsimp only
      rw [ha, ← hA, ite_eq_left hr3]
      have hz0 : ((s : Int) - 2) * (s - 2) - 1 ≤ 4 * (s * N - N * N - N) := by omega
      rcases Nat.le_total (bonus 0 l) (bonus 0 k) with g | g
      · rw [Nat.max_eq_left g]
        have := better (a := a) (A := A) (s := s) (r := r) (k := k) (l := l) (e := 0) (e' := 0) (by omega) (by omega) (by omega) (by omega) (by omega) hAs (by omega) (by omega) hF hz0 (bonus_le 0 k)
        grind
      · rw [Nat.max_eq_right g]
        have := better (a := a) (A := A) (s := s) (r := r) (k := l) (l := k) (e := 0) (e' := 0) (by omega) (by omega) (by omega) (by omega) (by omega) hAs (by omega) (by omega) hF hz0 (bonus_le 0 l)
        grind
  · refine lt_of_saving (by omega) (by omega) hc (S := A * (s + s) - a * (s * s + s * s) - s * s + a * ((1 + 1 + 0) * s) + (a - 1) * (s + s) + (s * N - N * N - 2 * N) - (a * a + a - 1)) ?_ fun k l => ?_
    · obtain ⟨D, hD⟩ := Shifted.exists_drawing (n := n) a A 1 1 s s N (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨D, hD.trans ?_⟩
      rw [hr3, ← hA, hcost, tri_one]
      push_cast
      grind
    · unfold w; dsimp only
      rw [ha, ← hA, ite_eq_right (by omega), ite_eq_left hr3]
      rcases Nat.le_total (bonus 0 l) (bonus 1 k) with g | g
      · rw [Nat.max_eq_left g]
        have := better (a := a) (A := A) (s := s) (r := r) (k := k) (l := l) (e := 1) (e' := 0) (by omega) (by omega) (by omega) (by omega) (by omega) hAs (by omega) (by omega) hF hz' (bonus_le 1 k)
        grind
      · rw [Nat.max_eq_right g]
        have := better (a := a) (A := A) (s := s) (r := r) (k := l) (l := k) (e := 0) (e' := 1) (by omega) (by omega) (by omega) (by omega) (by omega) hAs (by omega) (by omega) hF hz' (bonus_le 0 l)
        grind

/-- Let `p / q > 4 / 9`. For all large `m` with remainder 1 modulo 3 and all `n ≥ (p / q) m²` with remainder 2, the 3-page crossing number of `K_{m,n}` is smaller than
`⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋ - gain m n`. -/
theorem above_two {p q : Nat} (h : 4 * q < 9 * p) : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → m % 3 = 1 → n % 3 = 2 → p * (m * m) ≤ q * n → IsBookCrossingNumber m n 3 c →
    c + gain m n < (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  refine ⟨312 * q + 20, fun m n c hN hm hn hpq hc => ?_⟩
  rcases Nat.lt_or_ge n (m * m) with hnm | hnm
  case inr => exact beyond hm (by omega) hnm hc
  obtain ⟨a, rfl⟩ : ∃ a, m = 3 * a + 1 := ⟨m / 3, by omega⟩
  have ha : (3 * a + 1) / 3 = a := by omega
  have e1 : (3 * a + 1) * (3 * a + 1) = 9 * (a * a) + 6 * a + 1 := by grind
  rw [e1] at hnm hpq
  have q1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with g | g
    · have := Nat.mul_le_mul_right (9 * (a * a) + 6 * a + 1) (by omega : 1 ≤ p)
      subst g; omega
    · exact g
  obtain ⟨A, hA⟩ : ∃ A, A = n / 3 := ⟨_, rfl⟩
  have h2 : A ≤ 3 * (a * a) + 2 * a := by omega
  have h1 : 9 * (p * (a * a)) ≤ q * (3 * A + 2) := by
    have e2 : p * (9 * (a * a) + 6 * a + 1) = 9 * (p * (a * a)) + p * (6 * a + 1) := by grind
    have e3 : n = 3 * A + 2 := by omega
    rw [← e3]; omega
  -- `A = (2 a + 1) s + r`
  have hr := Nat.mod_lt A (by omega : 0 < 2 * a + 1)
  have hsr := Nat.div_add_mod A (2 * a + 1)
  generalize A / (2 * a + 1) = s at *
  generalize A % (2 * a + 1) = r at *
  have hs2 : s ≤ 2 * a := by
    rcases Nat.lt_or_ge (2 * a) s with g | g
    · exfalso
      have := Nat.mul_le_mul_left (2 * a + 1) g
      have e : (2 * a + 1) * (2 * a).succ = 4 * (a * a) + 4 * a + 1 := by grind
      omega
    · exact g
  have hAs : (A : Int) = (2 * a + 1) * s + r := by exact_mod_cast hsr.symm
  have hF := threshold_two (p := p) (q := q) (a := a) (A := A) (s := s) (r := r) (by omega) (by omega) (by omega) (by exact_mod_cast h1) (by omega) hAs
  have hsA : 3 * s ≤ A := by have := Nat.mul_le_mul_right s (by omega : 3 ≤ 2 * a + 1); omega
  obtain ⟨N, hz⟩ : ∃ N, s = 2 * N + 2 ∨ s = 2 * N + 3 := ⟨(s - 2) / 2, by omega⟩
  have hz' := best_N (s := s) (N := N) (j := 2) (by omega)
  have hcost := class_cost (a := a) (by omega)
  refine lt_of_saving (by omega) (by omega) hc (S := A * (s + s) - a * (s * s + s * s) - s * s + a * (3 * s) + (a - 1) * (s + s) + (s * N - N * N - 2 * N) - 2 * (a * a + a - 1)) ?_ fun k l => ?_
  · obtain ⟨D, hD⟩ := Shifted.exists_drawing (n := n) a A 2 1 s s N (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨D, hD.trans ?_⟩
    rw [hn, ← hA, hcost, tri_one, tri_pair]
    push_cast
    grind
  · unfold w; dsimp only
    rw [ha, ← hA, ite_eq_right (by omega), ite_eq_right (by omega)]
    rcases Nat.le_total (bonus 1 l) (bonus 1 k) with g | g
    · rw [Nat.max_eq_left g]
      have := better_two (a := a) (A := A) (s := s) (r := r) (k := k) (l := l) (by omega) (by omega) (by omega) (by omega) (by omega) hAs (by omega) hz' (bonus_four k)
      grind
    · rw [Nat.max_eq_right g]
      have := better_two (a := a) (A := A) (s := s) (r := r) (k := l) (l := k) (by omega) (by omega) (by omega) (by omega) (by omega) hAs (by omega) hz' (bonus_four l)
      grind

/-- both theorems together -/
theorem above_all (p q : Nat) : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → m % 3 = 1 → (n % 3 ≠ 2 ∧ 16 * (q * q) + 9 * (p * p) < 72 * (p * q)) ∨ (n % 3 = 2 ∧ 4 * q < 9 * p) →
    p * (m * m) ≤ q * n → IsBookCrossingNumber m n 3 c → c + gain m n < (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  by_cases h1 : 16 * (q * q) + 9 * (p * p) < 72 * (p * q) <;> by_cases h2 : 4 * q < 9 * p
  · obtain ⟨N1, H1⟩ := above h1
    obtain ⟨N2, H2⟩ := above_two h2
    exact ⟨N1 + N2, fun m n c hN hm hn hpq hc => hn.elim (fun r => H1 m n c (by omega) hm r.1 hpq hc) fun r => H2 m n c (by omega) hm r.1 hpq hc⟩
  · obtain ⟨N1, H1⟩ := above h1
    exact ⟨N1, fun m n c hN hm hn hpq hc => hn.elim (fun r => H1 m n c hN hm r.1 hpq hc) fun r => absurd r.2 h2⟩
  · obtain ⟨N2, H2⟩ := above_two h2
    exact ⟨N2, fun m n c hN hm hn hpq hc => hn.elim (fun r => absurd r.2 h1) fun r => H2 m n c hN hm r.1 hpq hc⟩
  · exact ⟨0, fun m n c hN hm hn hpq hc => hn.elim (fun r => absurd r.2 h1) fun r => absurd r.2 h2⟩
end BookCrossing.Ratio
