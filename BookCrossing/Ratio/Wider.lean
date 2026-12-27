import BookCrossing.Ratio.Family
import BookCrossing.Ratio.Above
import BookCrossing.Ratio.Kappa
/-!
# Drawings with one smaller group in the second part

One group of the second part has `n / 3 - i` vertices and the other two groups are as equal as possible. For `i = 0` these are the drawings from `Ratio/Upper.lean`. Here `i` is 1 or 2.
-/
namespace BookCrossing.Ratio
open BookCrossing BookCrossing.Check BookCrossing.Num BookCrossing.Blocks

/-- `⌊(k - e) ^ 2 / 4⌋` for `k ≥ e`, and 0 otherwise -/
def kap (e k : Nat) : Nat := (k - e) * (k - e) / 4
theorem kap_eq (e k : Nat) : ∃ N, 2 * N ≤ k - e ∧ (kap e k : Int) = N * (k - e - N) := by
  refine ⟨(k - e) / 2, by omega, ?_⟩
  unfold kap
  by_cases h : e ≤ k
  · obtain ⟨x, rfl⟩ : ∃ x, k = e + x := ⟨k - e, by omega⟩
    rw [Nat.add_sub_cancel_left]
    rcases (by omega : x = 2 * (x / 2) ∨ x = 2 * (x / 2) + 1) with g | g
    · generalize x / 2 = N at *
      subst g
      have e1 : 2 * N * (2 * N) = 4 * (N * N) := by grind
      rw [e1, Nat.mul_div_cancel_left _ (by decide)]
      push_cast; grind
    · generalize x / 2 = N at *
      subst g
      have e1 : (2 * N + 1) * (2 * N + 1) = 4 * (N * N + N) + 1 := by grind
      rw [e1, show (4 * (N * N + N) + 1) / 4 = N * N + N by omega]
      push_cast; grind
  · rw [show k - e = 0 by omega]; simp
/-- one more edge -/
theorem kap_step (e k : Nat) : kap e k ≤ kap e (k + 1) ∧ kap e (k + 1) ≤ kap e k + k := by
  unfold kap
  by_cases h : e ≤ k
  · rw [show k + 1 - e = (k - e) + 1 by omega]
    have hx : k - e ≤ k := Nat.sub_le _ _
    generalize k - e = x at *
    have e1 : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by grind
    rcases (by omega : x = 0 ∨ x = 1 ∨ 2 ≤ x) with rfl | rfl | g
    · exact ⟨by decide, Nat.zero_le _⟩
    · exact ⟨by decide, by show 1 ≤ 0 + k; omega⟩
    · rw [e1]; omega
  · rcases (by omega : k + 1 - e = 0 ∨ k + 1 - e = 1) with g | g <;> rw [g, show k - e = 0 by omega] <;> exact ⟨by decide, Nat.zero_le _⟩

/-- the crossing number is at most that of the drawings in `Family` -/
theorem family_le {a n c Y0 Y1 Y2 k l p q : Nat} (ha : 2 ≤ a) (h0 : 1 ≤ n) (hn : n = Y0 + Y1 + Y2) (_h1 : Y0 ≤ Y1) (h2 : Y0 ≤ Y2) (hk : k ≤ Y2) (hl : l ≤ Y1) (hp : p ≤ 1) (hq : q ≤ 1) (hpl : p ≤ l) (hqk : q ≤ k)
    (hc : IsBookCrossingNumber (3 * a + 1) n 3 c) :
    (c : Int) ≤ (3 * tri a + a) * (tri Y0 + tri Y1 + tri Y2) - ((k + l) * Y0 - a * (k * (k - (Y2 - Y0)) + l * (l - (Y1 - Y0))) - k * l + kap (Y2 - Y0) k)
      + tri (a - 1) * (p * (Y0 - Y1 + 1) + q * (Y0 - Y2 + 1) + p * q) := by
  obtain ⟨N, N1, N2⟩ := kap_eq (Y2 - Y0) k
  obtain ⟨D, hD⟩ := Family.exists_drawing a Y0 Y1 Y2 k l N p q hn h0 ha (by omega) hk hl hp hq hpl hqk
  have h : (c : Int) ≤ crossings D := by exact_mod_cast hc.2 D
  rw [hD] at h
  rw [N2, Int.ofNat_sub h2]
  refine Int.le_trans h (Int.le_of_eq ?_)
  grind

/-! ### The number of crossings saved -/
/-- `B` is the size of the smallest group, the other groups have `B + j` and `B + j'` vertices. -/
def V (a B j j' k l : Nat) : Int := (k + l) * B - a * (k * ((k : Int) - j) + l * ((l : Int) - j')) - k * l + (max (kap j k) (kap j' l) : Nat)
theorem V_symm (a B j j' k l : Nat) : V a B j j' k l = V a B j' j l k := by
  unfold V; rw [Nat.max_comm]; grind
/-- too many edges at one corner -/
theorem V_down {a B j j' k l : Nat} (ha : 1 ≤ a) (hk : B + j ≤ k) : V a B j j' (k + 1) l ≤ V a B j j' k l := by
  unfold V
  have s := (kap_step j k).2
  have m : max (kap j (k + 1)) (kap j' l) ≤ max (kap j k) (kap j' l) + k := by omega
  have k1 := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ a) (by omega : (0 : Int) ≤ 2 * k + 1 - j)
  generalize max (kap j (k + 1)) (kap j' l) = x at *
  generalize max (kap j k) (kap j' l) = y at *
  have e1 : (a : Int) * (((k + 1 : Nat) : Int) * (((k + 1 : Nat) : Int) - j) + l * ((l : Int) - j')) = a * (k * ((k : Int) - j) + l * ((l : Int) - j')) + a * (2 * k + 1 - j) := by push_cast; grind
  have e2 : (((k + 1 : Nat) : Int) + l) * B = (k + l) * B + B := by push_cast; grind
  have e3 : ((k + 1 : Nat) : Int) * l = k * l + l := by push_cast; grind
  rw [e1, e2, e3]
  omega
/-- the first edge at a corner -/
theorem V_up {a B j j' l : Nat} (hl : l ≤ B + j') (h : j' + a ≤ a * j) : V a B j j' 0 l ≤ V a B j j' 1 l := by
  unfold V
  have s : kap j 0 ≤ kap j 1 := (kap_step j 0).1
  have m : max (kap j 0) (kap j' l) ≤ max (kap j 1) (kap j' l) := by omega
  generalize max (kap j 0) (kap j' l) = x at *
  generalize max (kap j 1) (kap j' l) = y at *
  have h' : (j' : Int) + a ≤ a * j := by exact_mod_cast h
  have e1 : (a : Int) * (((1 : Nat) : Int) * (((1 : Nat) : Int) - j) + l * ((l : Int) - j')) = a * (((0 : Nat) : Int) * (((0 : Nat) : Int) - j) + l * ((l : Int) - j')) + a - a * j := by push_cast; grind
  have e2 : (((1 : Nat) : Int) + l) * B = (((0 : Nat) : Int) + l) * B + B := by push_cast; grind
  have e3 : ((1 : Nat) : Int) * l = ((0 : Nat) : Int) * l + l := by push_cast; grind
  rw [e1, e2, e3]
  omega
theorem V_low {a B j j' : Nat} (ha : 1 ≤ a) (l : Nat) : ∀ d k, k ≤ B + j + d → ∃ k', k' ≤ B + j ∧ (1 ≤ k → 1 ≤ B + j → 1 ≤ k') ∧ V a B j j' k l ≤ V a B j j' k' l := by
  intro d
  induction d with
  | zero => exact fun k h => ⟨k, by omega, fun g _ => g, Int.le_refl _⟩
  | succ d ih =>
    intro k h
    rcases (by omega : k ≤ B + j + d ∨ k = B + j + d + 1) with g | g
    · exact ih k g
    · subst g
      obtain ⟨k', k1, k2, k3⟩ := ih (B + j + d) (Nat.le_refl _)
      exact ⟨k', k1, fun _ g => k2 (by omega) g, Int.le_trans (V_down ha (by omega)) k3⟩
/-- Only `1 ≤ k ≤ B + j` matters. -/
theorem V_range {a B j j' l : Nat} (ha : 1 ≤ a) (hj : 1 ≤ j) (hl : l ≤ B + j') (h : j' + a ≤ a * j) (k : Nat) : ∃ k', 1 ≤ k' ∧ k' ≤ B + j ∧ V a B j j' k l ≤ V a B j j' k' l := by
  rcases Nat.eq_zero_or_pos k with rfl | g
  · exact ⟨1, Nat.le_refl _, by omega, V_up hl h⟩
  · obtain ⟨k', k1, k2, k3⟩ := V_low (B := B) (j := j) (j' := j') ha l k k (by omega)
    exact ⟨k', k2 g (by omega), k1, k3⟩

/-- **The drawings** for groups with `B`, `B + j'` and `B + j` vertices -/
theorem drawing_le {a n c B j j' Q k l : Nat} (ha : 2 ≤ a) (hn : n = 3 * B + j + j') (h0 : 1 ≤ n) (hk1 : 1 ≤ k) (hk : k ≤ B + j) (hl : l ≤ B + j') (hQ : (Q : Int) = j - 1 ∨ (1 ≤ l ∧ (Q : Int) = j + j' - 3))
    (hc : IsBookCrossingNumber (3 * a + 1) n 3 c) : (c : Int) ≤ (3 * tri a + a) * (tri B + tri (B + j') + tri (B + j) - Q) - V a B j j' k l + Q * (a * a + a - 1) := by
  have cl := class_cost (a := a) (by omega)
  have b1 : ((B + j' : Nat) : Int) = B + j' := by push_cast; rfl
  have b2 : ((B + j : Nat) : Int) = B + j := by push_cast; rfl
  have c1 : B + j - B = j := by omega
  have c2 : B + j' - B = j' := by omega
  unfold V
  rcases (by omega : max (kap j k) (kap j' l) = kap j k ∨ max (kap j k) (kap j' l) = kap j' l) with m | m
  · rw [m]
    rcases hQ with q | ⟨l1, q⟩
    · have h := family_le (p := 0) (q := 1) ha h0 (by omega) (by omega : B ≤ B + j') (by omega : B ≤ B + j) hk hl (by decide) (by decide) (by omega) hk1 hc
      rw [c1, b1, b2] at h
      rw [cl] at h ⊢
      rw [q]
      refine Int.le_trans h (Int.le_of_eq ?_)
      generalize (tri (a - 1) : Int) = t' at *
      clear h cl hk hl hk1 q
      grind
    · have h := family_le (p := 1) (q := 1) ha h0 (by omega) (by omega : B ≤ B + j') (by omega : B ≤ B + j) hk hl (by decide) (by decide) l1 hk1 hc
      rw [c1, b1, b2] at h
      rw [cl] at h ⊢
      rw [q]
      refine Int.le_trans h (Int.le_of_eq ?_)
      generalize (tri (a - 1) : Int) = t' at *
      clear h cl hk hl hk1 q
      grind
  · rw [m]
    rcases hQ with q | ⟨l1, q⟩
    · have h := family_le (p := 1) (q := 0) ha h0 (by omega) (by omega : B ≤ B + j) (by omega : B ≤ B + j') hl hk (by decide) (by decide) hk1 (by omega) hc
      rw [c2, b1, b2] at h
      rw [cl] at h ⊢
      rw [q]
      refine Int.le_trans h (Int.le_of_eq ?_)
      generalize (tri (a - 1) : Int) = t' at *
      clear h cl hk hl hk1 q
      grind
    · have h := family_le (p := 1) (q := 1) ha h0 (by omega) (by omega : B ≤ B + j) (by omega : B ≤ B + j') hl hk (by decide) (by decide) hk1 l1 hc
      rw [c2, b1, b2] at h
      rw [cl] at h ⊢
      rw [q]
      refine Int.le_trans h (Int.le_of_eq ?_)
      generalize (tri (a - 1) : Int) = t' at *
      clear h cl hk hl hk1 q
      grind

/-! ### The formula -/
/-- what is saved if the groups of the second part have the sizes `n / 3 - i`, `⌊x / 2⌋` and `⌈x / 2⌉` with `x = n - (n / 3 - i)`, for `m ≡ 1 (mod 3)`, compared with `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋` -/
def wide (m n i k l : Nat) : Int :=
  let a : Int := (m / 3 : Nat)
  let n0 := n / 3 - i; let n1 := (n - n0) / 2; let n2 := (n - n0 + 1) / 2
  (k + l) * n0 - a * (k * ((k : Int) - (n2 - n0 : Nat)) + l * ((l : Int) - (n1 - n0 : Nat))) - k * l + (max (kappa (n2 - n0) k) (kappa (n1 - n0) l) : Nat)
    - (a * a + a - 1) * ((n0 * (n0 - 1) / 2 + n1 * (n1 - 1) / 2 + n2 * (n2 - 1) / 2 : Nat) - ((n - 1) * (n - 2) / 6 : Nat))

theorem tri_half (n : Nat) : n * (n - 1) / 2 = tri n := by
  have h := tri_two n
  have e : n * (n - 1) = 2 * tri n := by
    rcases n with _ | n
    · rfl
    · rw [Nat.add_sub_cancel]
      have : (n + 1) * (n + 1) = (n + 1) * n + (n + 1) := Nat.mul_add_one _ _
      omega
  rw [e, Nat.mul_div_cancel_left _ (by decide)]
theorem tri_thirds (b r : Nat) (hr : r ≤ 2) (h : 1 ≤ b) : (3 * b + r - 1) * (3 * b + r - 2) / 6 = 3 * tri b + r * b := by
  have h2 := tri_two b
  obtain ⟨x, rfl⟩ : ∃ x, b = x + 1 := ⟨b - 1, by omega⟩
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
  · rw [show 3 * (x + 1) + 0 - 1 = 3 * x + 2 by omega, show 3 * (x + 1) + 0 - 2 = 3 * x + 1 by omega]
    have e : (3 * x + 2) * (3 * x + 1) = 6 * (3 * tri (x + 1)) + 2 := by grind
    rw [e]; omega
  · rw [show 3 * (x + 1) + 1 - 1 = 3 * x + 3 by omega, show 3 * (x + 1) + 1 - 2 = 3 * x + 2 by omega]
    have e : (3 * x + 3) * (3 * x + 2) = 6 * (3 * tri (x + 1) + (x + 1)) := by grind
    rw [e]; omega
  · rw [show 3 * (x + 1) + 2 - 1 = 3 * x + 4 by omega, show 3 * (x + 1) + 2 - 2 = 3 * x + 3 by omega]
    have e : (3 * x + 4) * (3 * x + 3) = 6 * (3 * tri (x + 1) + 2 * (x + 1)) := by grind
    rw [e]; omega
theorem tri_shift (b j : Nat) : tri (b + j) = tri b + b * j + tri j := by
  have h1 := tri_two (b + j)
  have h2 := tri_two b
  have h3 := tri_two j
  grind
/-- the formula in terms of the differences of the sizes -/
theorem wide_form {m n i k l B j j' Q : Nat} (h1 : n / 3 - i = B) (h2 : (n - B + 1) / 2 = B + j) (h3 : (n - B) / 2 = B + j') (hQ : tri B + tri (B + j') + tri (B + j) = (n - 1) * (n - 2) / 6 + Q) :
    wide m n i k l = (k + l) * B - (m / 3 : Nat) * (k * ((k : Int) - j) + l * ((l : Int) - j')) - k * l + (max (kappa j k) (kappa j' l) : Nat) - Q * ((m / 3 : Nat) * (m / 3 : Nat) + (m / 3 : Nat) - 1) := by
  unfold wide
  simp only [tri_half, h1, h2, h3, Nat.add_sub_cancel_left]
  rw [hQ]
  push_cast
  generalize (((n - 1) * (n - 2) / 6 : Nat) : Int) = T
  grind
theorem kappa_kap {e : Nat} (h : 1 ≤ e) (k : Nat) : kappa e k = kap e k := kappa_pos h k
theorem wide_eq {m n i k l B j j' Q : Nat} (h1 : n / 3 - i = B) (h2 : (n - B + 1) / 2 = B + j) (h3 : (n - B) / 2 = B + j') (hj : 1 ≤ j) (hj' : 1 ≤ j')
    (hQ : tri B + tri (B + j') + tri (B + j) = (n - 1) * (n - 2) / 6 + Q) : wide m n i k l = V (m / 3) B j j' k l - Q * ((m / 3 : Nat) * (m / 3 : Nat) + (m / 3 : Nat) - 1) := by
  rw [wide_form h1 h2 h3 hQ, kappa_kap hj, kappa_kap hj']; rfl
/-- **The upper bound**: for `m ≡ 1 (mod 3)` and all `7 ≤ m ≤ n` there are drawings with a smaller group that save `wide m n i k l` crossings. -/
theorem wide_le {m n c i : Nat} (hm : m % 3 = 1) (h7 : 7 ≤ m) (hmn : m ≤ n) (i1 : 1 ≤ i) (i2 : i ≤ 2) (hc : IsBookCrossingNumber m n 3 c) (k l : Nat) :
    c + wide m n i k l ≤ (((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) : Nat) : Int) := by
  obtain ⟨a, ha⟩ : ∃ a, a = m / 3 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = n / 3 := ⟨_, rfl⟩
  have em : m = 3 * a + 1 := by omega
  have a2 : 2 ≤ a := by omega
  have T := tri_thirds b (n % 3) (by omega) (by omega)
  rw [show 3 * b + n % 3 = n by omega] at T
  -- the numbers of the groups
  obtain ⟨B, j, j', Q, h1, h2, h3, hj, hj', hQ, hQ', q1, q2⟩ : ∃ B j j' Q : Nat, n / 3 - i = B ∧ (n - B + 1) / 2 = B + j ∧ (n - B) / 2 = B + j' ∧ 1 ≤ j ∧ 1 ≤ j' ∧ tri B + tri (B + j') + tri (B + j) = (n - 1) * (n - 2) / 6 + Q ∧
      ((Q : Int) = j - 1 ∨ (i = 2 ∧ (Q : Int) = j + j' - 3)) ∧ j' + a ≤ a * j ∧ (i = 2 → j + a ≤ a * j') := by
    rw [T, ← hb]
    have r2 : n % 3 < 3 := Nat.mod_lt _ (by decide)
    obtain ⟨x, hx⟩ : ∃ x, b = x + i := ⟨b - i, by omega⟩
    have t1 := tri_shift x 1
    have t2 := tri_shift x 2
    have t3 := tri_shift x 3
    have t4 := tri_shift x 4
    rw [show tri 1 = 0 from rfl] at t1
    rw [show tri 2 = 1 from rfl] at t2
    rw [show tri 3 = 3 from rfl] at t3
    rw [show tri 4 = 6 from rfl] at t4
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
    · rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with r | r | r
      · exact ⟨x, 2, 1, 1, by omega, by omega, by omega, by decide, by decide, by rw [r, hx]; omega, Or.inl rfl, by omega, fun g => absurd g (by decide)⟩
      · exact ⟨x, 2, 2, 1, by omega, by omega, by omega, by decide, by decide, by rw [r, hx]; omega, Or.inl rfl, by omega, fun g => absurd g (by decide)⟩
      · exact ⟨x, 3, 2, 2, by omega, by omega, by omega, by decide, by decide, by rw [r, hx]; omega, Or.inl rfl, by omega, fun g => absurd g (by decide)⟩
    · rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with r | r | r
      · exact ⟨x, 3, 3, 3, by omega, by omega, by omega, by decide, by decide, by rw [r, hx]; omega, Or.inr ⟨rfl, rfl⟩, by omega, fun _ => by omega⟩
      · exact ⟨x, 4, 3, 4, by omega, by omega, by omega, by decide, by decide, by rw [r, hx]; omega, Or.inr ⟨rfl, rfl⟩, by omega, fun _ => by omega⟩
      · exact ⟨x, 4, 4, 5, by omega, by omega, by omega, by decide, by decide, by rw [r, hx]; omega, Or.inr ⟨rfl, rfl⟩, by omega, fun _ => by omega⟩
  have hn : n = 3 * B + j + j' := by omega
  have key : ∃ k' l', 1 ≤ k' ∧ k' ≤ B + j ∧ l' ≤ B + j' ∧ (i = 2 → 1 ≤ l') ∧ V a B j j' k l ≤ V a B j j' k' l' := by
    obtain ⟨l1, g1, _, g2⟩ := V_low (a := a) (B := B) (j := j') (j' := j) (by omega) k l l (by omega)
    rw [V_symm, V_symm a B j' j l1 k] at g2
    obtain ⟨k', k1, k2, g3⟩ := V_range (a := a) (B := B) (j := j) (j' := j') (by omega) hj g1 q1 k
    by_cases h : i = 2
    · obtain ⟨l', l2, l3, g4⟩ := V_range (a := a) (B := B) (j := j') (j' := j) (by omega) hj' k2 (q2 h) l1
      rw [V_symm, V_symm a B j' j l' k'] at g4
      exact ⟨k', l', k1, k2, l3, fun _ => l2, Int.le_trans g2 (Int.le_trans g3 g4)⟩
    · exact ⟨k', l1, k1, k2, g1, fun g => absurd g h, Int.le_trans g2 g3⟩
  obtain ⟨k', l', k1, k2, l1, l2, le⟩ := key
  rw [wide_eq h1 h2 h3 hj hj' hQ, ← ha]
  subst em
  have h := drawing_le (Q := Q) a2 hn (by omega) k1 k2 l1 (hQ'.imp id fun g => ⟨l2 g.1, g.2⟩) hc
  have u : (((3 * a + 1 - 1) * (3 * a + 1 - 2) / 6 * ((n - 1) * (n - 2) / 6) : Nat) : Int) = (3 * tri a + a) * (((n - 1) * (n - 2) / 6 : Nat) : Int) := by
    have := tri_thirds a 1 (by decide) (by omega)
    rw [Int.natCast_mul, this]; push_cast; grind
  rw [u]
  have hQ2 : (tri B + tri (B + j') + tri (B + j) - Q : Int) = ((n - 1) * (n - 2) / 6 : Nat) := by omega
  rw [hQ2] at h
  omega

/-- The case `i = 0` is the formula with `w`. -/
theorem wide_zero (m n k l : Nat) (hn : 3 ≤ n) : wide m n 0 k l = w m n k l := by
  obtain ⟨b, hb⟩ : ∃ b, b = n / 3 := ⟨_, rfl⟩
  have t := tri_thirds b (n % 3) (by omega) (by omega)
  rw [show 3 * b + n % 3 = n by omega] at t
  have c0 : ∀ k, kappa 0 k = bonus 0 k := fun k => rfl
  have c1 : ∀ k, kappa 1 k = bonus 1 k := fun k => rfl
  have t1 := tri_shift b 1
  rw [show tri 1 = 0 from rfl] at t1
  unfold wide w
  simp only [tri_half, Nat.sub_zero]
  rw [t, ← hb]
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with r | r | r
  · rw [show (n - b + 1) / 2 = b by omega, show (n - b) / 2 = b by omega, r, ite_eq_left rfl, Nat.sub_self, c0, c0]
    have e : ((tri b + tri b + tri b : Nat) : Int) - ((3 * tri b + 0 * b : Nat) : Int) = 0 := by omega
    rw [e, Int.mul_zero]
    generalize ((max (bonus 0 k) (bonus 0 l) : Nat) : Int) = x
    grind
  · rw [show (n - b + 1) / 2 = b + 1 by omega, show (n - b) / 2 = b by omega, r, ite_eq_right (by decide), ite_eq_left rfl, Nat.sub_self, Nat.add_sub_cancel_left, c0, c1]
    have e : ((tri b + tri b + tri (b + 1) : Nat) : Int) - ((3 * tri b + 1 * b : Nat) : Int) = 0 := by omega
    rw [e, Int.mul_zero]
    generalize ((max (bonus 1 k) (bonus 0 l) : Nat) : Int) = x
    grind
  · rw [show (n - b + 1) / 2 = b + 1 by omega, show (n - b) / 2 = b + 1 by omega, r, ite_eq_right (by decide), ite_eq_right (by decide), Nat.add_sub_cancel_left, c1, c1]
    have e : ((tri b + tri (b + 1) + tri (b + 1) : Nat) : Int) - ((3 * tri b + 2 * b : Nat) : Int) = 0 := by omega
    rw [e, Int.mul_zero]
    generalize ((max (bonus 1 k) (bonus 1 l) : Nat) : Int) = x
    grind
end BookCrossing.Ratio
