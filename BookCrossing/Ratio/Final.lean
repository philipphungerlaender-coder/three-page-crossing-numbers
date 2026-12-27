import BookCrossing.Ratio.Exists
/-!
# The number `w m n k l`

`w_bounded`: only small `k` and `l` matter if `n / m` is bounded. `LowerRatio` is the lower bound for bounded `n / m`.
-/
namespace BookCrossing.Ratio
open BookCrossing BookCrossing.Check BookCrossing.Num

/-- the lower bound: every drawing has at least `U - w m n k l` crossings for suitable `k` and `l` -/
def LowerRatio : Prop := ∀ K : Nat, ∃ N : Nat, ∀ m n : Nat, N ≤ m → m ≤ n → n ≤ K * m → m % 3 = 1 → ∀ D : BookDrawing m n 3,
  ∃ k l : Nat, (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ (crossings D : Int) + w m n k l

theorem bonus_nil (e : Nat) : bonus e 0 = 0 := by
  unfold bonus; split
  · rfl
  · rw [Nat.zero_sub]
theorem bonus_le (e k : Nat) : 2 * (bonus e k : Int) ≤ k * k - k := by
  rcases k with _ | k
  · rw [bonus_nil]; decide
  · have h3 : ((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int) - ((k + 1 : Nat) : Int) = ((k * k + k : Nat) : Int) := by push_cast; grind
    rw [h3]
    unfold bonus
    split
    · rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]; omega
    · have h := Nat.mul_le_mul (by omega : k + 1 - e ≤ k) (by omega : k + 1 - e ≤ k)
      omega

/-- a corner with too many wrong edges saves nothing -/
theorem corner_le {K a b k e : Nat} {t : Int} (hb : 3 * b ≤ 3 * (K * a) + K) (ha : K + 1 ≤ a) (hk : K + 2 ≤ k) (ht : t ≤ 1) :
    (b : Int) * k - a * (k * k - t * k) + bonus e k ≤ 0 := by
  have h1 := bonus_le e k
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
  have h2 : ((K + 1 : Nat) : Int) * (2 * a - 1) ≤ q * (2 * a - 1) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have h3 : ((K + 1 : Nat) : Int) * (2 * a - 1) = 2 * ((K * a : Nat) : Int) + 2 * a - K - 1 := by push_cast; grind
  have h4 : 2 * (b : Int) ≤ q * (2 * a - 1) := by omega
  have h5 := Int.mul_le_mul_of_nonneg_left h4 (by omega : (0 : Int) ≤ (q + 1 : Nat))
  have h6 : 0 ≤ (a : Int) * ((1 - t) * (q + 1 : Nat)) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
  push_cast at *
  have e1 : 2 * ((b : Int) * (q + 1) - a * ((q + 1) * (q + 1) - t * (q + 1)) + bonus e (q + 1)) =
      (q + 1) * (2 * b) - (q + 1) * (q * (2 * a - 1)) - 2 * (a * ((1 - t) * (q + 1))) + (2 * bonus e (q + 1) - ((q + 1) * (q + 1) - (q + 1))) := by grind
  omega

/-- one form for the three remainders of `n` -/
theorem w_eq (m n : Nat) : ∃ s t : Int, ∃ e e' : Nat, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ s + t = (n % 3 : Nat) ∧ ∀ k l : Nat,
    w m n k l = ((n / 3 : Nat) * k - (m / 3 : Nat) * (k * k - s * k)) + ((n / 3 : Nat) * l - (m / 3 : Nat) * (l * l - t * l)) - k * l + (max (bonus e k) (bonus e' l) : Nat) := by
  unfold w
  dsimp only
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with r | r | r
  · refine ⟨0, 0, 0, 0, by omega, by omega, by omega, by omega, by omega, fun k l => ?_⟩
    rw [ite_eq_left r]
    generalize ((max (bonus 0 k) (bonus 0 l) : Nat) : Int) = x
    grind
  · refine ⟨1, 0, 1, 0, by omega, by omega, by omega, by omega, by omega, fun k l => ?_⟩
    rw [ite_eq_right (by omega), ite_eq_left r]
    generalize ((max (bonus 1 k) (bonus 0 l) : Nat) : Int) = x
    grind
  · refine ⟨1, 1, 1, 1, by omega, by omega, by omega, by omega, by omega, fun k l => ?_⟩
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    generalize ((max (bonus 1 k) (bonus 1 l) : Nat) : Int) = x
    grind

/-- the part of `w m n k l` that belongs to one corner, if `n` is not larger than `m` -/
theorem corner_other {A b s : Int} {e k : Nat} (hb : 1 ≤ b) (h : b ≤ A) (hs : s = 0 ∨ s = 1) : b * k - A * (k * k - s * k) + bonus e k ≤ s * b := by
  have hk := bonus_le e k
  have k2 : (0 : Int) ≤ k * k - k := by
    rcases (by omega : k = 0 ∨ 1 ≤ k) with rfl | r
    · decide
    · have := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ k) (by omega : (0 : Int) ≤ k); omega
  rcases hs with rfl | rfl
  · have p1 := Int.mul_le_mul_of_nonneg_right h (by omega : (0 : Int) ≤ k * k)
    have p2 := Int.mul_le_mul_of_nonneg_right hb k2
    rw [(Int.mul_sub b (k * k) k)] at p2
    simp only [Int.zero_mul, Int.sub_zero, Int.one_mul] at *
    omega
  · have p1 := Int.mul_le_mul_of_nonneg_right h k2
    have p2 := Int.mul_le_mul_of_nonneg_right hb (mul_self_nonneg ((k : Int) - 1))
    have p3 : (0 : Int) ≤ (k - 1) * (k - 2) := by
      rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | r
      · decide
      · decide
      · exact Int.mul_nonneg (by omega) (by omega)
    have e1 : ((k : Int) - 1) * (k - 1) = k * k - 2 * k + 1 := by grind
    have e2 : ((k : Int) - 1) * (k - 2) = k * k - 3 * k + 2 := by grind
    have e3 : b * (k * k - 2 * k + 1) = b * (k * k - k) - b * k + b := by grind
    rw [e1, e3] at p2
    rw [e2] at p3
    simp only [Int.one_mul] at *
    omega
/-- **The same formula with the two parts exchanged**: if `n / 3 ≤ m / 3`, then `w m n k l` is at most `0`, `⌊n / 3⌋` or `2 ⌊n / 3⌋ - 1` for the three remainders of `n`. -/
theorem w_other {m n : Nat} (hn : 3 ≤ n) (h : n / 3 ≤ m / 3) (k l : Nat) : w m n k l ≤ (n % 3 : Nat) * (n / 3 : Nat) - (if n % 3 = 2 then 1 else 0) := by
  obtain ⟨s, t, e, e', s0, s1, t0, t1, st, hw⟩ := w_eq m n
  rw [hw]
  have b1 : (1 : Int) ≤ (n / 3 : Nat) := by omega
  have hA : ((n / 3 : Nat) : Int) ≤ (m / 3 : Nat) := by omega
  rw [← st]
  have c1 := corner_other (e := e) (k := k) b1 hA (s := s) (by omega)
  have c2 := corner_other (e := e') (k := l) b1 hA (s := t) (by omega)
  generalize ((n / 3 : Nat) : Int) = b at *
  generalize ((m / 3 : Nat) : Int) = A at *
  have mx : ((max (bonus e k) (bonus e' l) : Nat) : Int) ≤ bonus e k + bonus e' l := by omega
  have kl : (0 : Int) ≤ k * l := Int.mul_nonneg (by omega) (by omega)
  have e1 : (s + t) * b = s * b + t * b := Int.add_mul _ _ _
  rw [e1]
  split
  · obtain rfl : s = 1 := by omega
    obtain rfl : t = 1 := by omega
    rcases (by omega : k = 0 ∨ l = 0 ∨ 1 ≤ k ∧ 1 ≤ l) with rfl | rfl | r
    · rw [bonus_nil] at *; simp only [Int.ofNat_zero, Int.mul_zero, Int.zero_mul] at *; omega
    · rw [bonus_nil] at *; simp only [Int.ofNat_zero, Int.mul_zero] at *; omega
    · have := Int.mul_le_mul (by omega : (1 : Int) ≤ k) (by omega : (1 : Int) ≤ l) (by omega) (by omega)
      omega
  · omega

/-- `w m n k l` without its last summand, for `m = 3 a - 2` -/
theorem w_low {m n a b : Nat} (hm : m + 2 = 3 * a) (k l : Nat) :
    (n = 3 * b → (b : Int) * (k + l) - (a - 1) * (k * k + l * l) - k * l ≤ w m n k l) ∧
    (n + 1 = 3 * b → ((b : Int) - 1) * (k + l) - (a - 1) * (k * k - k + l * l - l) - k * l ≤ w m n k l) ∧
    (n + 2 = 3 * b → ((b : Int) - 1) * (k + l) - (a - 1) * (k * k - k + l * l) - k * l ≤ w m n k l) := by
  have e : ((m / 3 : Nat) : Int) = a - 1 := by omega
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have e' : ((n / 3 : Nat) : Int) = b := by omega
    unfold w; dsimp only
    rw [ite_eq_left (by omega), e, e']; omega
  · have e' : ((n / 3 : Nat) : Int) = b - 1 := by omega
    unfold w; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), e, e']; omega
  · have e' : ((n / 3 : Nat) : Int) = b - 1 := by omega
    unfold w; dsimp only
    rw [ite_eq_right (by omega), ite_eq_left (by omega), e, e']; omega

/-- only `k, l ≤ K + 1` matter if `n ≤ K m` -/
theorem w_bounded {K m n : Nat} (hm : m % 3 = 1) (hK : 3 * K + 4 ≤ m) (hn : n ≤ K * m) (k l : Nat) : ∃ k' l', k' ≤ K + 1 ∧ l' ≤ K + 1 ∧ w m n k l ≤ w m n k' l' := by
  obtain ⟨s, t, e, e', _, hs, _, ht, _, h⟩ := w_eq m n
  have hb : 3 * (n / 3) ≤ 3 * (K * (m / 3)) + K := by
    have e1 : K * m = 3 * (K * (m / 3)) + K := by
      have : m = 3 * (m / 3) + 1 := by omega
      calc K * m = K * (3 * (m / 3) + 1) := congrArg _ this
        _ = _ := by rw [Nat.mul_add, Nat.mul_left_comm]; omega
    omega
  have step1 : ∃ k', k' ≤ K + 1 ∧ w m n k l ≤ w m n k' l := by
    rcases (by omega : k ≤ K + 1 ∨ K + 2 ≤ k) with g | g
    · exact ⟨k, g, Int.le_refl _⟩
    · refine ⟨0, by omega, ?_⟩
      have c := corner_le (e := e) hb (by omega) g hs
      have p : (0 : Int) ≤ k * l := Int.mul_nonneg (by omega) (by omega)
      have q : max (bonus e k) (bonus e' l) ≤ bonus e k + max (bonus e 0) (bonus e' l) := by
        rw [bonus_nil]; omega
      rw [h, h]
      generalize max (bonus e k) (bonus e' l) = x at *
      generalize max (bonus e 0) (bonus e' l) = y at *
      simp only [Int.ofNat_zero, Int.mul_zero, Int.zero_mul, Int.sub_zero, Int.zero_add]
      omega
  obtain ⟨k', k1, k2⟩ := step1
  rcases (by omega : l ≤ K + 1 ∨ K + 2 ≤ l) with g | g
  · exact ⟨k', l, k1, g, k2⟩
  · refine ⟨k', 0, k1, by omega, Int.le_trans k2 ?_⟩
    have c := corner_le (e := e') hb (by omega) g ht
    have p : (0 : Int) ≤ k' * l := Int.mul_nonneg (by omega) (by omega)
    have q : max (bonus e k') (bonus e' l) ≤ bonus e' l + max (bonus e k') (bonus e' 0) := by
      rw [bonus_nil]; omega
    rw [h, h]
    generalize max (bonus e k') (bonus e' l) = x at *
    generalize max (bonus e k') (bonus e' 0) = y at *
    simp only [Int.ofNat_zero, Int.mul_zero, Int.sub_zero, Int.add_zero]
    omega

theorem le_top (F : Nat → Int) : ∀ r i, i ≤ r → F i ≤ maxUpTo F r
  | 0, i, h => by rw [Nat.le_zero.mp h]; exact Int.le_refl _
  | r + 1, i, h => by
    rcases (by omega : i = r + 1 ∨ i ≤ r) with g | g
    · rw [g]; exact Int.le_max_right _ _
    · exact Int.le_trans (le_top F r i g) (Int.le_max_left _ _)
theorem top_eq (F : Nat → Int) : ∀ r, ∃ i, i ≤ r ∧ maxUpTo F r = F i
  | 0 => ⟨0, Nat.le_refl _, rfl⟩
  | r + 1 => by
    obtain ⟨i, h, e⟩ := top_eq F r
    show ∃ i, i ≤ r + 1 ∧ max (maxUpTo F r) (F (r + 1)) = F i
    rcases Int.le_total (maxUpTo F r) (F (r + 1)) with g | g
    · exact ⟨r + 1, Nat.le_refl _, Int.max_eq_right g⟩
    · exact ⟨i, by omega, by rw [Int.max_eq_left g]; exact e⟩
theorem w_zero (m n : Nat) : w m n 0 0 = 0 := by
  obtain ⟨s, t, e, e', _, _, _, _, _, h⟩ := w_eq m n
  rw [h, bonus_nil, bonus_nil]
  simp
theorem U_cast {m n : Nat} (hm : 2 ≤ m) (hn : 2 ≤ n) : (((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) : Nat) : Int) = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  push_cast [Int.ofNat_sub (by omega : 1 ≤ m), Int.ofNat_sub hm, Int.ofNat_sub (by omega : 1 ≤ n), Int.ofNat_sub hn]; rfl
end BookCrossing.Ratio
