import BookCrossing.Square.Values
/-!
# The lower bound for all large `m ≤ n` up to a multiple of `m²`

`lower_saving`: if `m = 3 a + 1` and `n` is at most a multiple of `m²` (`Bound`), then no drawing is better than the formula `saving` with `i ≤ 2`. For bounded `n / m` this is `lower_ratio`, and otherwise it follows from `Cor3.full`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

/-- `10 ^ 24` -/
local notation "𝓔" => (1000000000000000000000000 : Int)

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- **The lower bound** for all sizes of the groups, if `b / a` is large and `b / a²` is smaller than the bound -/
theorem Close.lower_saving (h : Close L a b D sb sa) {x : Int} (hx : 100000 ≤ x) (hL : 𝓔 ≤ L) (xL : 2 * x ≤ L) (ha : 150091000000000000000000000000 * 150091000000000000000000000000 ≤ a) (ax : 1000000000000000000 * (x * x) ≤ a) (bx : 1000000000000000000 * (x * x) * a ≤ b)
    (hm : m + 2 = 3 * a) {d : Nat} (hd : n + d = 3 * b) (hd2 : d ≤ 2) (mar : 1000 * ((a : Int) * a) ≤ x * (tn d * (a * a) - td d * b)) :
    ∃ i k l : Nat, Rng m i k l ∧ tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (crossings D : Int) + 4 * saving m n i k l := by
  by_cases B : ∃ i k l : Nat, Rng m i k l ∧ tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (crossings D : Int) + 4 * saving m n i k l
  · exact B
  have aa := Int.mul_pos (by omega : 0 < (a : Int)) (by omega : 0 < (a : Int))
  have r2 : 11 * (b : Int) ≤ 40 * (a * a) := by
    refine bound_max hd2 (Int.le_of_lt aa) (Int.not_lt.1 fun g => ?_)
    have := Int.mul_nonneg (by omega : 0 ≤ x) (by omega : 0 ≤ (td d : Int) * b - tn d * (a * a))
    have e : x * ((td d : Int) * b - tn d * (a * a)) = -(x * (tn d * (a * a) - td d * b)) := by grind
    omega
  have xx : 10000000000 ≤ x * x := Int.mul_le_mul hx hx (by decide) (by omega)
  have ab : 10000000000000000000000000000 * (a : Int) ≤ b := Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega : 10000000000000000000000000000 ≤ 1000000000000000000 * (x * x)) (by omega)) bx
  have b28 : b ≤ 28 * (a * a * (a * a)) := by
    have k := Nat.le_mul_of_pos_left (a * a) (Nat.mul_pos (by omega : 0 < a) (by omega : 0 < a))
    have r2' : 11 * b ≤ 40 * (a * a) := Int.ofNat_le.1 (by push_cast; exact r2)
    omega
  have B0 : Btr a b (crossings D) (tri a (3 * a - m) * tri b (3 * b - n)) :=
    btr_of_saving hm hd hd2 (by omega) (by omega) r2 fun i k l hi => Int.not_le.1 fun g => B ⟨i, k, l, hi, g⟩
  obtain ⟨R, z, aR, size⟩ := h.drw hL ha (by omega) b28 hm (by omega) (by omega) B0.zero
  rcases dev_cases h.ga_lt z.hX hm with g | ⟨c, hc, t0, t1, t2⟩
  · exact (z.even (by omega) g (by omega) B0).elim
  · obtain ⟨r, s, C⟩ := z.cor hc t0 t1 t2
    have e4 : 2 * x * (2 * x) = 4 * (x * x) := by grind
    exact (⟨C, C.no_swap (by omega) (by omega) (by omega) B0, by omega⟩ : Cor3 R L a b D sb sa c _ _ _ r s).full (by omega) hx ax bx (size (2 * x) (by rw [e4]; omega)) xL hd mar
end
/-- `n / m²` is at most `p / q`, where `p / q` is smaller than `26 / 27`, `17 / 18` and `40 / 33` for `n ≡ 0, 1, 2 (mod 3)` -/
def Bound (p q m n : Nat) : Prop := q * n ≤ p * (m * m) ∧ (n % 3 = 0 ∧ 27 * p < 26 * q ∨ n % 3 = 1 ∧ 18 * p < 17 * q ∨ n % 3 = 2 ∧ 33 * p < 40 * q)
/-- the bound for `b / a²` -/
theorem Bound.margin {p q m n a b d : Nat} (h : Bound p q m n) (hm : m + 2 = 3 * a) (ha : 100 * (p + q) ≤ a) (hd : n + d = 3 * b) (hd2 : d ≤ 2) (p1 : 1 ≤ p) : 1 ≤ q ∧ (a : Int) * a ≤ q * (tn d * (a * a) - td d * b) := by
  obtain ⟨h1, h2⟩ := h
  have q1 : 1 ≤ q := by omega
  refine ⟨q1, ?_⟩
  -- `q b ≤ 3 p a²`
  have k : (q : Int) * b ≤ 3 * (p * (a * a)) := by
    have h1 : (q : Int) * n ≤ p * (m * m) := by exact_mod_cast h1
    have e1 : (m : Int) = 3 * a - 2 := by omega
    have e2 : (n : Int) = 3 * b - d := by omega
    rw [e1, e2] at h1
    have e3 : (q : Int) * (3 * b - d) = 3 * (q * b) - q * d := by grind
    have e4 : (p : Int) * ((3 * a - 2) * (3 * a - 2)) = 9 * (p * (a * a)) - 12 * (p * a) + 4 * p := by grind
    rw [e3, e4] at h1
    have k1 := Int.mul_le_mul_of_nonneg_left (by omega : (d : Int) ≤ 2) (by omega : (0 : Int) ≤ q)
    have k2 := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ p) (by omega : (0 : Int) ≤ a)
    omega
  have aa := mul_self_nonneg (a : Int)
  have e : ∀ u v : Int, (q : Int) * (u * (a * a) - v * b) = u * (q * (a * a)) - v * (q * b) := fun u v => by grind
  rw [e]
  rcases (by omega : (d = 0 ∧ n % 3 = 0) ∨ (d = 1 ∧ n % 3 = 2) ∨ (d = 2 ∧ n % 3 = 1)) with ⟨rfl, f⟩ | ⟨rfl, f⟩ | ⟨rfl, f⟩ <;> simp only [tn, td]
  · have := Int.mul_le_mul_of_nonneg_right (by omega : 27 * (p : Int) + 1 ≤ 26 * q) aa
    have e1 : (27 * (p : Int) + 1) * (a * a) = 27 * (p * (a * a)) + a * a := by grind
    have e2 : 26 * (q : Int) * (a * a) = 26 * (q * (a * a)) := Int.mul_assoc _ _ _
    omega
  · have := Int.mul_le_mul_of_nonneg_right (by omega : 33 * (p : Int) + 1 ≤ 40 * q) aa
    have e1 : (33 * (p : Int) + 1) * (a * a) = 33 * (p * (a * a)) + a * a := by grind
    have e2 : 40 * (q : Int) * (a * a) = 40 * (q * (a * a)) := Int.mul_assoc _ _ _
    omega
  · have := Int.mul_le_mul_of_nonneg_right (by omega : 18 * (p : Int) + 1 ≤ 17 * q) aa
    have e1 : (18 * (p : Int) + 1) * (a * a) = 18 * (p * (a * a)) + a * a := by grind
    have e2 : 17 * (q : Int) * (a * a) = 17 * (q * (a * a)) := Int.mul_assoc _ _ _
    omega
/-- **The lower bound** for `m = 3 a + 1`, where `n / m²` is at most `p / q` -/
theorem lower_saving (p q : Nat) : ∃ N : Nat, ∀ m n : Nat, N ≤ m → m ≤ n → Bound p q m n → m % 3 = 1 → ∀ D : BookDrawing m n 3,
    ∃ i k l : Nat, Rng m i k l ∧ (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ (crossings D : Int) + saving m n i k l := by
  obtain ⟨x, hx⟩ : ∃ x : Nat, x = 100000 * q := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Nat, Q = 1000000000000000000 * (x * x) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Nat, M = 150091000000000000000000000000 * 150091000000000000000000000000 := ⟨_, rfl⟩
  obtain ⟨N1, h1⟩ := lower_ratio (2 * Q)
  obtain ⟨N2, h2⟩ := optimal_close (1000000000000000000000000 + 2 * x)
  refine ⟨N1 + N2 + 3 * M + 6 * Q + 300 * (p + q) + 100, fun m n hm hmn hn e1 D => ?_⟩
  by_cases r : n ≤ 2 * Q * m
  · obtain ⟨k, l, h⟩ := h1 m n (by omega) hmn r e1 D
    obtain ⟨k', l', k1, l1, h'⟩ := w_bounded e1 (by omega) r k l
    refine ⟨0, k', l', ⟨by decide, fun _ => ⟨by omega, by omega⟩, by omega, by omega⟩, ?_⟩
    rw [saving_zero m n k' l' (by omega)]; omega
  · obtain ⟨D', sb, sa, hD, near⟩ := h2 m n (by omega) (by omega)
    obtain ⟨a, ha⟩ : ∃ a, a = (m + 2) / 3 := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = (n + 2) / 3 := ⟨_, rfl⟩
    rw [← ha, ← hb] at near
    have p1 : 1 ≤ p := by
      refine Nat.pos_of_ne_zero fun e => ?_
      subst e
      have := Nat.mul_le_mul_right n (by have := hn.2; omega : 1 ≤ q)
      have := hn.1
      omega
    obtain ⟨q1, mar⟩ := hn.margin (a := a) (b := b) (d := 3 * b - n) (by omega) (by omega) (by omega) (by omega) p1
    have hab : Q * a ≤ b := by
      have k1 : 2 * Q * m = 2 * (Q * m) := Nat.mul_assoc _ _ _
      have k2 := Nat.mul_le_mul_left Q (by omega : 3 * a ≤ 2 * m)
      have k3 : Q * (3 * a) = 3 * (Q * a) := Nat.mul_left_comm _ _ _
      have k4 : Q * (2 * m) = 2 * (Q * m) := Nat.mul_left_comm _ _ _
      omega
    have mar : 1000 * ((a : Int) * a) ≤ x * (tn (3 * b - n) * (a * a) - td (3 * b - n) * b) := by
      have e : (x : Int) * (tn (3 * b - n) * (a * a) - td (3 * b - n) * b) = 100000 * (q * (tn (3 * b - n) * (a * a) - td (3 * b - n) * b)) := by rw [show (x : Int) = 100000 * q by omega]; exact Int.mul_assoc _ _ _
      have aa := mul_self_nonneg (a : Int)
      rw [e]; omega
    have hQ' : (Q : Int) = 1000000000000000000 * ((x : Int) * x) := by have := Int.natCast_mul x x; omega
    obtain ⟨i, k, l, hi, h⟩ := near.lower_saving (x := x) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [← hQ']; exact_mod_cast hab) (by omega) (by omega) (by omega) mar
    refine ⟨i, k, l, hi, Int.le_trans (from_tri (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h) ?_⟩
    have := hD D
    omega
end BookCrossing.Stable
