import BookCrossing.Ratio.Table
/-!
# When do groups of almost the same size suffice?

The largest value of `saving m n i k l` for fixed `i` is known up to `O(m)` (`saving_up`, `saving_near`). This decides whether `i = 0` or `i = 1` is better: the threshold for `n / m²` is `4 - 8 √2 / 3` if `n` leaves the remainder 0 or 1 modulo 3, and `4 / 9` if `n` leaves the remainder 2.
-/
namespace BookCrossing.Ratio
open BookCrossing BookCrossing.Num

/-- 2 if two groups at a corner have the same size, and otherwise 1 -/
def equal : Nat → Nat → Int
  | 0, 0 => 2 | 0, _ => 1 | 1, _ => 1 | _, 0 => 2 | _, _ => 1
/-- four times the largest value of the formula, up to `O(a)`; here `a = ⌊m / 3⌋` and `q` is about `b / (2 a)` -/
def peak (d i : Nat) (a b q : Int) : Int := 8 * (q * b) - 8 * (a * (q * q)) + 4 * ((gap2 d i + gap1 d i : Nat) * (a * q)) - (4 - equal d i) * (q * q) - 4 * (more d i * (a * a))

/-- a quadratic function -/
theorem peak_num {a x y : Int} (ha : 0 ≤ a) (hy : y ≤ 48 * a) (hy' : -(48 * a) ≤ y) : y * x - 3 * (a * (x * x)) ≤ 192 * a := by
  have h := Int.mul_nonneg ha (mul_self_nonneg (x - 8))
  have h' := Int.mul_nonneg ha (mul_self_nonneg (x + 8))
  have e : a * ((x - 8) * (x - 8)) = a * (x * x) - 16 * (a * x) + 64 * a := by grind
  have e' : a * ((x + 8) * (x + 8)) = a * (x * x) + 16 * (a * x) + 64 * a := by grind
  rcases (by omega : 0 ≤ x ∨ x ≤ 0) with g | g
  · have := Int.mul_le_mul_of_nonneg_right hy g
    have e2 : 48 * a * x = 48 * (a * x) := Int.mul_assoc _ _ _
    omega
  · have := Int.mul_le_mul_of_nonneg_right hy' (by omega : 0 ≤ -x)
    have e2 : -(48 * a) * -x = 48 * (a * x) := by grind
    have e3 : y * -x = -(y * x) := Int.mul_neg _ _
    omega
theorem up_num {a b q k l j j' h M β : Int} (ha : 4 ≤ a) (q0 : 0 ≤ q) (q3 : q ≤ 3 * a) (h1 : 2 * (a * q) ≤ b) (h2 : b ≤ 2 * (a * q) + 2 * a) (hk : 0 ≤ k) (hl : 0 ≤ l) (hj : 0 ≤ j ∧ j ≤ 4) (hj' : 0 ≤ j' ∧ j' ≤ 4) (hβ : 0 ≤ β)
    (hh : h = 1 ∨ h = 2) (hM : 4 * M ≤ h * (k * k) ∨ 4 * M ≤ h * (l * l)) :
    4 * ((k + l) * (b - β) - a * (k * (k - j) + l * (l - j')) - k * l + M) ≤ 8 * (q * b) - 8 * (a * (q * q)) + 4 * ((j + j') * (a * q)) - (4 - h) * (q * q) + 384 * a := by
  obtain ⟨u, rfl⟩ : ∃ u, k = q + u := ⟨k - q, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, l = q + v := ⟨l - q, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, b = 2 * (a * q) + r := ⟨b - 2 * (a * q), by omega⟩
  have β1 := Int.mul_nonneg (by omega : 0 ≤ q + u + (q + v)) hβ
  have aj : ∀ j : Int, 0 ≤ j ∧ j ≤ 4 → 0 ≤ a * j ∧ a * j ≤ 4 * a := fun j g => ⟨Int.mul_nonneg (by omega) g.1, by have := Int.mul_le_mul_of_nonneg_left g.2 (by omega : 0 ≤ a); omega⟩
  have a1 := aj j hj
  have a2 := aj j' hj'
  have uv := mul_self_nonneg (u + v)
  have au := Int.mul_nonneg (by omega : 0 ≤ a - 4) (mul_self_nonneg u)
  have av := Int.mul_nonneg (by omega : 0 ≤ a - 4) (mul_self_nonneg v)
  have uu := mul_self_nonneg u
  have vv := mul_self_nonneg v
  have p := fun (s t : Int) (hs : s = 0 ∨ s = 2 * (h * q)) (ht : t = 0 ∨ t = 2 * (h * q)) => (⟨peak_num (x := u) (y := 4 * r + 4 * (a * j) - 4 * q + s) (by omega : 0 ≤ a) (by rcases hh with rfl | rfl <;> omega) (by rcases hh with rfl | rfl <;> omega),
    peak_num (x := v) (y := 4 * r + 4 * (a * j') - 4 * q + t) (by omega : 0 ≤ a) (by rcases hh with rfl | rfl <;> omega) (by rcases hh with rfl | rfl <;> omega)⟩ : _ ∧ _)
  rcases hM with hM | hM
  · have p1 := p (2 * (h * q)) 0 (Or.inr rfl) (Or.inl rfl)
    clear p aj
    rcases hh with rfl | rfl <;> grind
  · have p1 := p 0 (2 * (h * q)) (Or.inl rfl) (Or.inr rfl)
    clear p aj
    rcases hh with rfl | rfl <;> grind
theorem equal_cases {d i : Nat} (hd : d ≤ 2) (hi : i ≤ 2) : (equal d i = 2 ∧ gap1 d i = 0) ∨ (equal d i = 1 ∧ 1 ≤ gap1 d i) := by
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;> rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide
theorem gap_le (d i : Nat) : gap1 d i ≤ gap2 d i := by unfold gap1 gap2; split <;> simp_all
section
variable {m n a b d i q : Nat} (hm : m = 3 * a + 1) (hn : n + d = 3 * b) (hd : d ≤ 2) (hi : i ≤ 2) (ha : 4 ≤ a) (hb : 5 ≤ b) (q3 : q ≤ 3 * a)
include hm hn hd hi ha hb q3
/-- **An upper bound for the formula** for fixed `i` -/
theorem saving_up (h1 : 2 * ((a : Int) * q) ≤ b) (h2 : (b : Int) ≤ 2 * (a * q) + 2 * a) (k l : Nat) : 4 * saving m n i k l ≤ peak d i a b q + 384 * a := by
  obtain ⟨t1, t2, _⟩ := table_le hd hi
  rw [saving_table (a := a + 1) (by omega) hn hd hi hb]
  have hM : 4 * ((max (bonus (gap2 d i) k) (bonus (gap1 d i) l) : Nat) : Int) ≤ equal d i * ((k : Int) * k) ∨ 4 * ((max (bonus (gap2 d i) k) (bonus (gap1 d i) l) : Nat) : Int) ≤ equal d i * ((l : Int) * l) := by
    have key : ∀ e k : Nat, gap1 d i ≤ e → 4 * (bonus e k : Int) ≤ equal d i * ((k : Int) * k) := fun e k he => by
      rcases equal_cases hd hi with ⟨g, _⟩ | ⟨g, g'⟩ <;> rw [g]
      · have := Int.ofNat_le.2 (bonus_half e k)
        push_cast at this; omega
      · have := Nat.mul_le_mul (Nat.sub_le k e) (Nat.sub_le k e)
        have := Int.ofNat_le.2 (by rw [bonus_pos (by omega)]; omega : 4 * bonus e k ≤ k * k)
        push_cast at this; omega
    have m1 := key _ k (gap_le d i)
    have m2 := key _ l (Nat.le_refl _)
    rcases (by omega : max (bonus (gap2 d i) k) (bonus (gap1 d i) l) = bonus (gap2 d i) k ∨ max (bonus (gap2 d i) k) (bonus (gap1 d i) l) = bonus (gap1 d i) l) with r | r <;> rw [r]
    · exact Or.inl m1
    · exact Or.inr m2
  have k1 := up_num (a := a) (b := b) (q := q) (k := k) (l := l) (j := gap2 d i) (j' := gap1 d i) (h := equal d i) (β := short d i) (by omega) (by omega) (by omega) h1 h2 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by have := equal_cases hd hi; omega) hM
  have k2 := Int.mul_nonneg (by omega : (0 : Int) ≤ more d i) (by omega : (0 : Int) ≤ a - 1)
  unfold form peak
  generalize ((max (bonus (gap2 d i) k) (bonus (gap1 d i) l) : Nat) : Int) = M at *
  push_cast at k1 ⊢
  grind
/-- the formula for `k = l = q` -/
theorem saving_near : peak d i a b q - 150 * a ≤ 4 * saving m n i q q := by
  obtain ⟨t1, t2, t3⟩ := table_le hd hi
  rw [saving_table (a := a + 1) (by omega) hn hd hi hb]
  have hM : equal d i * ((q : Int) * q) - 8 * q - 4 ≤ 4 * ((max (bonus (gap2 d i) q) (bonus (gap1 d i) q) : Nat) : Int) := by
    rcases equal_cases hd hi with ⟨g, g'⟩ | ⟨g, g'⟩ <;> rw [g]
    · have h1 := Int.ofNat_le.2 (Nat.le_max_right (bonus (gap2 d i) q) (bonus (gap1 d i) q))
      rw [g'] at h1 ⊢
      have h2 : q * q ≤ 2 * bonus 0 q + q + 1 := by
        have e : q * q = q * (q - 1) + q := by
          rcases q with _ | q
          · rfl
          · rw [Nat.add_sub_cancel]; exact Nat.mul_add_one _ _
        show _ ≤ 2 * (q * (q - 1) / 2) + q + 1
        omega
      have h2 := Int.ofNat_le.2 h2
      push_cast at h2
      omega
    · have h1 := bonus_low t1 q
      have h2 := Int.ofNat_le.2 (Nat.le_max_left (bonus (gap2 d i) q) (bonus (gap1 d i) q))
      omega
  have h3 := Int.mul_nonneg (by omega : (0 : Int) ≤ q) (by omega : (0 : Int) ≤ 3 - short d i)
  have h4 : (more d i : Int) ≤ 5 := by
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;> rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide
  have h5 := Int.mul_nonneg (by omega : (0 : Int) ≤ 5 - more d i) (by omega : (0 : Int) ≤ a - 1)
  unfold form peak
  generalize ((max (bonus (gap2 d i) q) (bonus (gap1 d i) q) : Nat) : Int) = M at *
  push_cast
  grind
end

/-! ### The conditions for a quotient `p / t` -/
theorem below_num {p t a b q : Int} (p0 : 0 ≤ p) (h : (p < t ∧ 72 * (p * t) < 16 * (t * t) + 9 * (p * p)) ∨ 9 * p < 4 * t) (ha : 3000 * (t * t) ≤ a) (hb : 3 * (t * b) ≤ p * (9 * (a * a) + 6 * a + 1) + 2 * t) (h1 : 2 * (a * q) ≤ b) (q0 : 0 ≤ q) :
    q ≤ a ∧ (p < t ∧ 72 * (p * t) < 16 * (t * t) + 9 * (p * p) → 12 * (a * q) + 534 * a ≤ q * q + 4 * (a * a)) ∧ (9 * p < 4 * t → 12 * (a * q) + 534 * a ≤ 8 * (a * a)) := by
  have p9 : 9 * p ≤ 4 * t ∧ 1 ≤ t := by
    rcases h with ⟨h1, h2⟩ | h
    · refine ⟨Int.not_lt.1 fun g => ?_, by omega⟩
      have k := Int.mul_nonneg (by omega : 0 ≤ 3 * p - t) (by omega : 0 ≤ t - p)
      have e : (3 * p - t) * (t - p) = 4 * (p * t) - 3 * (p * p) - t * t := by grind
      have := mul_self_nonneg p
      have := mul_self_nonneg t
      omega
    · omega
  have tt : t ≤ t * t := by have := Int.mul_le_mul_of_nonneg_left p9.2 (by omega : 0 ≤ t); omega
  have a0 : 0 < a := by omega
  -- `s = 2 t q`
  have s1 : 2 * (t * q) ≤ 3 * (p * a) + 2 * p + 1 := by
    refine Int.not_lt.1 fun g => ?_
    have k1 := Int.mul_le_mul_of_nonneg_left (by omega : 3 * (p * a) + 2 * p + 2 ≤ 2 * (t * q)) (by omega : 0 ≤ 3 * a)
    have k2 := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ t)
    have e1 : 3 * a * (3 * (p * a) + 2 * p + 2) = p * (9 * (a * a) + 6 * a + 1) + 6 * a - p := by grind
    have e2 : 3 * a * (2 * (t * q)) = 3 * (t * (2 * (a * q))) := by grind
    omega
  have pa := Int.mul_le_mul_of_nonneg_right p9.1 (by omega : 0 ≤ a)
  have e1 : 9 * p * a = 9 * (p * a) := Int.mul_assoc _ _ _
  have e2 : 4 * t * a = 4 * (t * a) := Int.mul_assoc _ _ _
  have ta := Int.mul_le_mul_of_nonneg_right p9.2 (by omega : 0 ≤ a)
  have tq := Int.mul_nonneg (by omega : 0 ≤ t) q0
  refine ⟨?_, fun ⟨g1, g2⟩ => ?_, fun g => ?_⟩
  · refine Int.le_of_mul_le_mul_left (a := t) ?_ (by omega)
    omega
  · -- the quadratic function decreases
    have k := Int.mul_nonneg (by omega : 0 ≤ 3 * (p * a) + 2 * p + 1 - 2 * (t * q)) (by omega : 0 ≤ 24 * (t * a) - 2 * (t * q) - (3 * (p * a) + 2 * p + 1))
    have k2 := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ 16 * (t * t) + 9 * (p * p) - 72 * (p * t)) (mul_self_nonneg a)
    have k3 := Int.mul_le_mul_of_nonneg_right ha (by omega : 0 ≤ a)
    obtain ⟨c, hc⟩ : ∃ c, c = 2 * p + 1 := ⟨_, rfl⟩
    have k4 := Int.mul_le_mul_of_nonneg_left (by omega : c ≤ 2 * t) (by omega : 0 ≤ 24 * (t * a))
    have k5 := Int.mul_nonneg (Int.mul_nonneg p0 (by omega : 0 ≤ a)) (by omega : 0 ≤ c)
    have k6 := mul_self_nonneg c
    have k7 := Int.mul_nonneg (mul_self_nonneg t) (by omega : 0 ≤ a)
    refine Int.le_of_mul_le_mul_left (a := 4 * (t * t)) ?_ (by omega)
    have f1 : (3 * (p * a) + 2 * p + 1 - 2 * (t * q)) * (24 * (t * a) - 2 * (t * q) - (3 * (p * a) + 2 * p + 1)) =
        72 * (p * t * (a * a)) + 24 * (t * a * c) - 9 * (p * p * (a * a)) - 6 * (p * a * c) - c * c - 48 * (t * t * (a * q)) + 4 * (t * t * (q * q)) := by subst hc; grind
    have f2 : (16 * (t * t) + 9 * (p * p) - 72 * (p * t)) * (a * a) = 16 * (t * t * (a * a)) + 9 * (p * p * (a * a)) - 72 * (p * t * (a * a)) := by grind
    have f3 : 3000 * (t * t) * a = 3000 * (t * t * a) := Int.mul_assoc _ _ _
    have f4 : 24 * (t * a) * c = 24 * (t * a * c) := Int.mul_assoc _ _ _
    have f5 : 24 * (t * a) * (2 * t) = 48 * (t * t * a) := by grind
    have f6 : 4 * (t * t) * (12 * (a * q) + 534 * a) = 48 * (t * t * (a * q)) + 2136 * (t * t * a) := by grind
    have f7 : 4 * (t * t) * (q * q + 4 * (a * a)) = 4 * (t * t * (q * q)) + 16 * (t * t * (a * a)) := by grind
    rw [f1] at k
    rw [f2] at k2
    rw [f3] at k3
    rw [f4, f5] at k4
    rw [f6, f7]
    omega
  · refine Int.le_of_mul_le_mul_left (a := t) ?_ (by omega)
    have k1 := Int.mul_le_mul_of_nonneg_left s1 (by omega : 0 ≤ 6 * a)
    have k2 := Int.mul_le_mul_of_nonneg_right (by omega : 9 * p + 1 ≤ 4 * t) (mul_self_nonneg a)
    have k3 := Int.mul_le_mul_of_nonneg_right ha (by omega : 0 ≤ a)
    have k4 := Int.mul_le_mul_of_nonneg_right tt (by omega : 0 ≤ a)
    have k5 := Int.mul_le_mul_of_nonneg_right (by omega : 2 * p + 1 ≤ 2 * t) (by omega : 0 ≤ a)
    grind
theorem above_num {p t a b q : Int} (p0 : 0 ≤ p) (t0 : 1 ≤ t) (ha : 3000 * (t * t) ≤ a) (hb : p * (9 * (a * a) + 6 * a + 1) ≤ 3 * (t * b)) (h2 : b ≤ 2 * (a * q) + 2 * a) (q3 : q ≤ 3 * a) :
    (16 * (t * t) + 9 * (p * p) < 72 * (p * t) → q * q + 4 * (a * a) + 534 * a < 12 * (a * q)) ∧ (4 * t < 9 * p → 8 * (a * a) + 534 * a < 12 * (a * q)) := by
  have tt : t ≤ t * t := by have := Int.mul_le_mul_of_nonneg_left t0 (by omega : 0 ≤ t); omega
  have a0 : 0 < a := by omega
  have s1 : 3 * (p * a) ≤ 2 * (t * q) + 2 * t := by
    refine Int.le_of_mul_le_mul_left (a := 3 * a) ?_ (by omega)
    have k2 := Int.mul_le_mul_of_nonneg_left h2 (by omega : 0 ≤ t)
    have k3 := Int.mul_nonneg p0 (by omega : 0 ≤ a)
    have e1 : 3 * a * (3 * (p * a)) = p * (9 * (a * a) + 6 * a + 1) - 6 * (p * a) - p := by grind
    have e2 : 3 * a * (2 * (t * q) + 2 * t) = 3 * (t * (2 * (a * q) + 2 * a)) := by grind
    omega
  have tq := Int.mul_le_mul_of_nonneg_left q3 (by omega : 0 ≤ t)
  have e3 : t * (3 * a) = 3 * (t * a) := Int.mul_left_comm _ _ _
  have ta := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ a) (by omega : 0 ≤ t)
  have k3 := Int.mul_le_mul_of_nonneg_right ha (by omega : 0 ≤ a)
  refine ⟨fun g => ?_, fun g => ?_⟩
  · have k := Int.mul_nonneg (by omega : 0 ≤ 2 * (t * q) - (3 * (p * a) - 2 * t)) (by omega : 0 ≤ 24 * (t * a) - 2 * (t * q) - (3 * (p * a) - 2 * t))
    have k2 := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ 72 * (p * t) - 16 * (t * t) - 9 * (p * p)) (mul_self_nonneg a)
    have k5 := Int.mul_nonneg (Int.mul_nonneg p0 (by omega : 0 ≤ a)) (by omega : 0 ≤ t)
    have k6 := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ a) (by omega : 0 ≤ t * t)
    refine Int.lt_of_mul_lt_mul_left (a := 4 * (t * t)) ?_ (by omega)
    have f1 : (2 * (t * q) - (3 * (p * a) - 2 * t)) * (24 * (t * a) - 2 * (t * q) - (3 * (p * a) - 2 * t)) =
        48 * (t * t * (a * q)) - 4 * (t * t * (q * q)) - 72 * (p * t * (a * a)) + 48 * (t * t * a) + 9 * (p * p * (a * a)) - 12 * (p * a * t) + 4 * (t * t) := by grind
    have f2 : (72 * (p * t) - 16 * (t * t) - 9 * (p * p)) * (a * a) = 72 * (p * t * (a * a)) - 16 * (t * t * (a * a)) - 9 * (p * p * (a * a)) := by grind
    have f3 : 3000 * (t * t) * a = 3000 * (t * t * a) := Int.mul_assoc _ _ _
    have f6 : 4 * (t * t) * (12 * (a * q)) = 48 * (t * t * (a * q)) := by grind
    have f7 : 4 * (t * t) * (q * q + 4 * (a * a) + 534 * a) = 4 * (t * t * (q * q)) + 16 * (t * t * (a * a)) + 2136 * (t * t * a) := by grind
    rw [f1] at k
    rw [f2] at k2
    rw [f3] at k3
    rw [f6, f7]
    omega
  · refine Int.lt_of_mul_lt_mul_left (a := t) ?_ (by omega)
    have k1 := Int.mul_le_mul_of_nonneg_left s1 (by omega : 0 ≤ 6 * a)
    have k2 := Int.mul_le_mul_of_nonneg_right (by omega : 4 * t + 1 ≤ 9 * p) (mul_self_nonneg a)
    have k4 := Int.mul_le_mul_of_nonneg_right tt (by omega : 0 ≤ a)
    grind

/-! ### The theorems -/
/-- the numbers `a`, `b`, `d` and `q` -/
theorem numbers {m n : Nat} (hm : m % 3 = 1) (h4 : 4 ≤ m) : ∃ a b d q : Nat, a = m / 3 ∧ m = 3 * a + 1 ∧ n + d = 3 * b ∧ d ≤ 2 ∧ (d = 1 ↔ n % 3 = 2) ∧ 2 * ((a : Int) * q) ≤ b ∧ (b : Int) ≤ 2 * (a * q) + 2 * a := by
  refine ⟨m / 3, (n + 2) / 3, 3 * ((n + 2) / 3) - n, (n + 2) / 3 / (2 * (m / 3)), rfl, by omega, by omega, by omega, by omega, ?_⟩
  have g0 := Nat.div_add_mod ((n + 2) / 3) (2 * (m / 3))
  have g2 := Nat.mod_lt ((n + 2) / 3) (by omega : 2 * (m / 3) > 0)
  generalize (n + 2) / 3 / (2 * (m / 3)) = q at *
  have g4 : ((2 * (m / 3) * q : Nat) : Int) = 2 * ((m / 3 : Nat) * q) := by push_cast; exact Int.mul_assoc _ _ _
  omega
/-- **Below the threshold** the formula with `i = 0` is at least as good as the ones with `i = 1` and `i = 2`. -/
theorem saving_below (p t : Nat) : ∃ N : Nat, ∀ m n : Nat, N ≤ m → m ≤ n → m % 3 = 1 → t * n ≤ p * (m * m) → (n % 3 ≠ 2 ∧ p < t ∧ 72 * (p * t) < 16 * (t * t) + 9 * (p * p)) ∨ (n % 3 = 2 ∧ 9 * p < 4 * t) →
    ∀ i k l : Nat, 1 ≤ i → i ≤ 2 → ∃ k' l' : Nat, k' ≤ m / 3 ∧ l' ≤ m / 3 ∧ saving m n i k l ≤ saving m n 0 k' l' := by
  refine ⟨9000 * (t * t) + 20, fun m n hN hmn hm h c i k l i1 i2 => ?_⟩
  obtain ⟨a, b, d, q, ha, em, en, hd, d1, h1, h2⟩ := numbers (n := n) hm (by omega)
  have hb : 3 * (t * b) ≤ p * (9 * (a * a) + 6 * a + 1) + 2 * t := by
    have e1 : m * m = 9 * (a * a) + 6 * a + 1 := by rw [em]; grind
    have e2 := Nat.mul_le_mul_left t (by omega : 3 * b ≤ n + 2)
    have e3 : t * (3 * b) = 3 * (t * b) := Nat.mul_left_comm _ _ _
    have e4 : t * (n + 2) = t * n + 2 * t := by rw [Nat.mul_add, Nat.mul_comm t 2]
    rw [← e1]; omega
  have c' : ((p : Int) < t ∧ 72 * ((p : Int) * t) < 16 * ((t : Int) * t) + 9 * ((p : Int) * p)) ∨ 9 * (p : Int) < 4 * t := by
    rcases c with ⟨_, c1, c2⟩ | ⟨_, c1⟩
    · exact Or.inl ⟨by omega, by exact_mod_cast c2⟩
    · exact Or.inr (by omega)
  obtain ⟨q1, n1, n2⟩ := below_num (a := a) (b := b) (q := q) (by omega) c' (by rw [← Int.natCast_mul]; omega) (by exact_mod_cast hb) h1 (by omega)
  refine ⟨q, q, by omega, by omega, ?_⟩
  have u := saving_up em en hd i2 (by omega) (by omega) (by omega) h1 h2 k l
  have v := saving_near (i := 0) em en hd (by decide) (by omega) (by omega) (by omega : q ≤ 3 * a)
  have qq := Int.mul_le_mul q1 q1 (by omega) (by omega)
  have key : peak d i a b q + 384 * a ≤ peak d 0 a b q - 150 * a := by
    unfold peak
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;> rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;> simp only [gap2, gap1, more, equal] <;> omega
  omega
/-- the formula with `i = 0` for large `b` -/
theorem saving_far {m n a b d : Nat} (hm : m = 3 * a + 1) (hn : n + d = 3 * b) (hd : d ≤ 2) (ha : 1 ≤ a) (hb : 5 ≤ b) (h : 2 * ((a : Int) * a) ≤ b) {k l : Nat} (hk : k ≤ a) (hl : l ≤ a) :
    4 * saving m n 0 k l ≤ 8 * ((a : Int) * b) - 8 * (a * ((a : Int) * a)) + 10 * ((a : Int) * a) := by
  rw [saving_table (a := a + 1) (by omega) hn hd (by decide) hb]
  have hj : gap2 d 0 ≤ 1 ∧ gap1 d 0 ≤ 1 ∧ more d 0 = 0 := by rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;> decide
  have one : ∀ k j : Nat, k ≤ a → j ≤ 1 → (k : Int) * (b - short d 0) - a * (k * ((k : Int) - j)) ≤ a * b - a * ((a : Int) * a) + a * a := fun k j g g' => by
    have k1 := Int.mul_nonneg (by omega : (0 : Int) ≤ a - k) (by have := Int.mul_le_mul_of_nonneg_left (by omega : (a : Int) + k ≤ 2 * a) (by omega : (0 : Int) ≤ a); have e : (a : Int) * (2 * a) = 2 * (a * a) := Int.mul_left_comm _ _ _; omega : (0 : Int) ≤ b - a * (a + k))
    have k2 := Int.mul_nonneg (by omega : (0 : Int) ≤ k) (by omega : (0 : Int) ≤ short d 0)
    have k3 := Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ a) (by omega : (0 : Int) ≤ k)) (by omega : (0 : Int) ≤ 1 - j)
    have k4 := Int.mul_le_mul_of_nonneg_left (by omega : (k : Int) ≤ a) (by omega : (0 : Int) ≤ a)
    grind
  have kap : ∀ e k : Nat, k ≤ a → 2 * (bonus e k : Int) ≤ (a : Int) * a := fun e k g => by
    have := Int.ofNat_le.2 (Nat.le_trans (bonus_half e k) (Nat.mul_le_mul g g))
    push_cast at this; exact this
  have m1 := kap (gap2 d 0) k hk
  have m2 := kap (gap1 d 0) l hl
  have o1 := one k _ hk hj.1
  have o2 := one l _ hl hj.2.1
  have kl := Int.mul_nonneg (by omega : (0 : Int) ≤ k) (by omega : (0 : Int) ≤ l)
  unfold form
  rw [hj.2.2]
  have mm : 2 * ((max (bonus (gap2 d 0) k) (bonus (gap1 d 0) l) : Nat) : Int) ≤ (a : Int) * a := by omega
  generalize ((max (bonus (gap2 d 0) k) (bonus (gap1 d 0) l) : Nat) : Int) = M at *
  push_cast
  grind
/-- **Above the threshold** the formula with `i = 1` is better than the one with `i = 0`. -/
theorem saving_above (p t : Nat) : ∃ N : Nat, ∀ m n : Nat, N ≤ m → m ≤ n → m % 3 = 1 → p * (m * m) ≤ t * n → (n % 3 ≠ 2 ∧ 16 * (t * t) + 9 * (p * p) < 72 * (p * t)) ∨ (n % 3 = 2 ∧ 4 * t < 9 * p) →
    ∀ k l : Nat, k ≤ m / 3 → l ≤ m / 3 → ∃ k' l' : Nat, saving m n 0 k l < saving m n 1 k' l' := by
  refine ⟨9000 * (t * t) + 6000, fun m n hN hmn hm h c k l hk hl => ?_⟩
  obtain ⟨a, b, d, q, ha, em, en, hd, d1, h1, h2⟩ := numbers (n := n) hm (by omega)
  have hb : p * (9 * (a * a) + 6 * a + 1) ≤ 3 * (t * b) := by
    have e1 : m * m = 9 * (a * a) + 6 * a + 1 := by rw [em]; grind
    have e2 := Nat.mul_le_mul_left t (by omega : n ≤ 3 * b)
    have e3 : t * (3 * b) = 3 * (t * b) := Nat.mul_left_comm _ _ _
    rw [← e1]; omega
  have t0 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with g | g
    · exfalso
      subst g
      rcases c with ⟨_, c⟩ | ⟨_, c⟩
      · simp at c
      · have := Nat.mul_le_mul_right (9 * (a * a) + 6 * a + 1) (by omega : 1 ≤ p)
        omega
    · exact g
  by_cases f : q ≤ 3 * a
  · refine ⟨q, q, ?_⟩
    have u := saving_up (i := 0) em en hd (by decide) (by omega) (by omega) f h1 h2 k l
    have v := saving_near (i := 1) em en hd (by decide) (by omega) (by omega) f
    obtain ⟨n1, n2⟩ := above_num (p := p) (t := t) (a := a) (b := b) (q := q) (by omega) (by omega) (by rw [← Int.natCast_mul]; omega) (by exact_mod_cast hb) h2 (by omega)
    have key : peak d 0 a b q + 384 * a < peak d 1 a b q - 150 * a := by
      unfold peak
      rcases c with ⟨c0, c⟩ | ⟨c0, c⟩
      · have := n1 (by exact_mod_cast c)
        rcases (by omega : d = 0 ∨ d = 2) with rfl | rfl <;> simp only [gap2, gap1, more, equal] <;> omega
      · have := n2 (by omega)
        obtain rfl : d = 1 := d1.2 c0
        simp only [gap2, gap1, more, equal]; omega
    omega
  · -- `n` is large
    refine ⟨2 * a, 2 * a, ?_⟩
    have aq := Int.mul_le_mul_of_nonneg_left (by omega : 3 * (a : Int) + 1 ≤ q) (by omega : (0 : Int) ≤ a)
    have e1 : (a : Int) * (3 * a + 1) = 3 * (a * a) + a := by grind
    rw [e1] at aq
    have aa := mul_self_nonneg (a : Int)
    have u := saving_far em en hd (by omega) (by omega) (by omega) (by omega : k ≤ a) (by omega : l ≤ a)
    have v := saving_near (i := 1) em en hd (by decide) (by omega) (by omega) (by omega : 2 * a ≤ 3 * a)
    have ab := Int.mul_le_mul_of_nonneg_left (by omega : 6 * ((a : Int) * a) + 2 * a ≤ b) (by omega : (0 : Int) ≤ a)
    have a2 := Int.mul_le_mul_of_nonneg_right (by omega : (100 : Int) ≤ a) (by omega : (0 : Int) ≤ a)
    have a3 := Int.mul_nonneg (by omega : (0 : Int) ≤ a) aa
    have e2 : peak d 1 a b ((2 * a : Nat) : Int) = 16 * ((a : Int) * b) - 32 * (a * ((a : Int) * a)) + 8 * ((gap2 d 1 + gap1 d 1 : Nat) * ((a : Int) * a)) - 4 * ((4 - equal d 1) * ((a : Int) * a)) - 4 * (more d 1 * ((a : Int) * a)) := by unfold peak; push_cast; grind
    have e3 : (a : Int) * (6 * ((a : Int) * a) + 2 * a) = 6 * (a * ((a : Int) * a)) + 2 * (a * a) := by grind
    rw [e2] at v
    rw [e3] at ab
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;> simp only [gap2, gap1, more, equal] at v <;> omega
end BookCrossing.Ratio
