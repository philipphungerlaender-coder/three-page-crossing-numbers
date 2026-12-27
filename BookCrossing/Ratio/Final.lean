import BookCrossing.Ratio.Exists
/-!
# The 3-page crossing number of `K_{m,n}` for `m = 3 a + 1` and `m ≤ n ≤ K m`

The upper bound comes from `upper_ratio`, the lower bound `LowerRatio` is a hypothesis in this file.
-/
namespace BookCrossing.Ratio
open BookCrossing BookCrossing.Check BookCrossing.Num

/-- the lower bound: every drawing has at least `U - w m n k l` crossings for suitable `k` and `l` -/
def LowerRatio : Prop := ∀ K : Nat, ∃ N : Nat, ∀ m n : Nat, N ≤ m → m ≤ n → n ≤ K * m → m % 3 = 1 → ∀ D : BookDrawing m n 3,
  ∃ k l : Nat, (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ (crossings D : Int) + w m n k l

theorem bonus_le (e k : Nat) : 2 * (bonus e k : Int) ≤ k * k - k := by
  unfold bonus
  rcases k with _ | k
  · split <;> decide
  · have h : (k + 1) * (k + 1 - 1) = k * k + k := by rw [Nat.add_sub_cancel]; grind
    have h2 : (k + 1 - 1) * (k + 1 - 1) = k * k := by rw [Nat.add_sub_cancel]
    rw [h, h2]
    have h3 : ((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int) - ((k + 1 : Nat) : Int) = ((k * k + k : Nat) : Int) := by push_cast; grind
    rw [h3]
    split <;> omega
theorem bonus_nil (e : Nat) : bonus e 0 = 0 := by unfold bonus; split <;> rfl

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
theorem w_eq (m n : Nat) : ∃ s t : Int, ∃ e e' : Nat, s ≤ 1 ∧ t ≤ 1 ∧ ∀ k l : Nat,
    w m n k l = ((n / 3 : Nat) * k - (m / 3 : Nat) * (k * k - s * k)) + ((n / 3 : Nat) * l - (m / 3 : Nat) * (l * l - t * l)) - k * l + (max (bonus e k) (bonus e' l) : Nat) := by
  unfold w
  dsimp only
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with r | r | r
  · refine ⟨0, 0, 0, 0, by omega, by omega, fun k l => ?_⟩
    rw [ite_eq_left r]
    generalize ((max (bonus 0 k) (bonus 0 l) : Nat) : Int) = x
    grind
  · refine ⟨1, 0, 1, 0, by omega, by omega, fun k l => ?_⟩
    rw [ite_eq_right (by omega), ite_eq_left r]
    generalize ((max (bonus 1 k) (bonus 0 l) : Nat) : Int) = x
    grind
  · refine ⟨1, 1, 1, 1, by omega, by omega, fun k l => ?_⟩
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    generalize ((max (bonus 1 k) (bonus 1 l) : Nat) : Int) = x
    grind

/-- only `k, l ≤ K + 1` matter if `n ≤ K m` -/
theorem w_bounded {K m n : Nat} (hm : m % 3 = 1) (hK : 3 * K + 4 ≤ m) (hn : n ≤ K * m) (k l : Nat) : ∃ k' l', k' ≤ K + 1 ∧ l' ≤ K + 1 ∧ w m n k l ≤ w m n k' l' := by
  obtain ⟨s, t, e, e', hs, ht, h⟩ := w_eq m n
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

/-- **The exact values**: for all sufficiently large `m = 3 a + 1` and all `n` with `m ≤ n ≤ K m`, the 3-page crossing number of `K_{m,n}` is `U` minus the maximum of `w m n k l` over all `k` and `l`. -/
theorem exact_ratio_of (low : LowerRatio) (K : Nat) : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → m ≤ n → n ≤ K * m → m % 3 = 1 → IsBookCrossingNumber m n 3 c →
    (∃ k l : Nat, k ≤ K + 1 ∧ l ≤ K + 1 ∧ (c : Int) + w m n k l = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6)) ∧
      ∀ k l : Nat, (c : Int) + w m n k l ≤ (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨N, h⟩ := low K
  refine ⟨N + 6 * K + 16, fun m n c hm hmn hn h3 hc => ?_⟩
  have up : ∀ k l : Nat, (c : Int) + w m n k l ≤ (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := fun k l => by
    obtain ⟨k', l', k1, l1, q⟩ := w_bounded h3 (by omega) hn k l
    obtain ⟨D, hD⟩ := upper_ratio m n k' l' h3 (by omega) hmn
    have := hc.2 D
    omega
  refine ⟨?_, up⟩
  obtain ⟨⟨D, hD⟩, _⟩ := hc
  obtain ⟨k, l, q⟩ := h m n (by omega) hmn hn h3 D
  obtain ⟨k', l', k1, l1, q'⟩ := w_bounded h3 (by omega) hn k l
  refine ⟨k', l', k1, l1, Int.le_antisymm (up k' l') ?_⟩
  rw [← hD]; omega

/-! ### One formula for all remainders -/
/-- maximum of `F 0, …, F r` -/
def top (F : Nat → Int) : Nat → Int
  | 0 => F 0
  | r + 1 => max (top F r) (F (r + 1))
theorem le_top (F : Nat → Int) : ∀ r i, i ≤ r → F i ≤ top F r
  | 0, i, h => by rw [Nat.le_zero.mp h]; exact Int.le_refl _
  | r + 1, i, h => by
    rcases (by omega : i = r + 1 ∨ i ≤ r) with g | g
    · rw [g]; exact Int.le_max_right _ _
    · exact Int.le_trans (le_top F r i g) (Int.le_max_left _ _)
theorem top_eq (F : Nat → Int) : ∀ r, ∃ i, i ≤ r ∧ top F r = F i
  | 0 => ⟨0, Nat.le_refl _, rfl⟩
  | r + 1 => by
    obtain ⟨i, h, e⟩ := top_eq F r
    show ∃ i, i ≤ r + 1 ∧ max (top F r) (F (r + 1)) = F i
    rcases Int.le_total (top F r) (F (r + 1)) with g | g
    · exact ⟨r + 1, Nat.le_refl _, Int.max_eq_right g⟩
    · exact ⟨i, by omega, by rw [Int.max_eq_left g]; exact e⟩
/-- How many crossings are saved compared with `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋`; here `m ≤ n`. -/
def gain (m n : Nat) : Nat :=
  if m % 3 = 1 then (top (fun k => top (fun l => w m n k l) (m / 3)) (m / 3)).toNat
  else if m % 3 = 2 ∧ n % 3 = 1 then 2 * (m / 3) - 1
  else 0
theorem w_zero (m n : Nat) : w m n 0 0 = 0 := by
  obtain ⟨s, t, e, e', _, _, h⟩ := w_eq m n
  rw [h, bonus_nil, bonus_nil]
  simp
/-- for `m % 3 = 1` the gain is the largest `w m n k l` with `k, l ≤ m / 3` -/
theorem gain_one {m n : Nat} (hm : m % 3 = 1) : (∃ k l, k ≤ m / 3 ∧ l ≤ m / 3 ∧ (gain m n : Int) = w m n k l) ∧ ∀ k l, k ≤ m / 3 → l ≤ m / 3 → w m n k l ≤ gain m n := by
  have t1 : ∀ k l, k ≤ m / 3 → l ≤ m / 3 → w m n k l ≤ top (fun k => top (fun l => w m n k l) (m / 3)) (m / 3) := fun k l k1 l1 =>
    Int.le_trans (le_top (fun l => w m n k l) _ l l1) (le_top (fun k => top (fun l => w m n k l) (m / 3)) _ k k1)
  have g : (gain m n : Int) = top (fun k => top (fun l => w m n k l) (m / 3)) (m / 3) := by
    unfold gain; rw [ite_eq_left hm]
    exact Int.toNat_of_nonneg (by rw [← w_zero m n]; exact t1 0 0 (Nat.zero_le _) (Nat.zero_le _))
  obtain ⟨i, i1, i2⟩ := top_eq (fun k => top (fun l => w m n k l) (m / 3)) (m / 3)
  obtain ⟨j, j1, j2⟩ := top_eq (fun l => w m n i l) (m / 3)
  exact ⟨⟨i, j, i1, j1, by rw [g, i2, j2]⟩, fun k l k1 l1 => by rw [g]; exact t1 k l k1 l1⟩
theorem U_cast {m n : Nat} (hm : 2 ≤ m) (hn : 2 ≤ n) : (((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) : Nat) : Int) = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  push_cast [Int.ofNat_sub (by omega : 1 ≤ m), Int.ofNat_sub hm, Int.ofNat_sub (by omega : 1 ≤ n), Int.ofNat_sub hn]; rfl
/-- **The upper bound** for all `4 ≤ m ≤ n` with `m % 3 = 1`. -/
theorem gain_le {m n c : Nat} (hm : 4 ≤ m) (hmn : m ≤ n) (h3 : m % 3 = 1) (hc : IsBookCrossingNumber m n 3 c) : c + gain m n ≤ (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨⟨k, l, k1, l1, g⟩, _⟩ := gain_one (n := n) h3
  obtain ⟨D, hD⟩ := upper_corners m n k l h3 hm k1 l1 hmn
  have h := hc.2 D
  have res : ((c + gain m n : Nat) : Int) ≤ (((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) : Nat) : Int) := by
    rw [U_cast (by omega) (by omega), Int.natCast_add, g]; omega
  exact_mod_cast res
theorem gain_of {K : Nat} (low : LowerRatio) : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → m ≤ n → n ≤ K * m → m % 3 = 1 → IsBookCrossingNumber m n 3 c →
    c + gain m n = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨N, h⟩ := low K
  refine ⟨N + 3 * K + 7, fun m n c hm hmn hn h3 hc => Nat.le_antisymm (gain_le (by omega) hmn h3 hc) ?_⟩
  obtain ⟨⟨D, hD⟩, _⟩ := hc
  obtain ⟨k, l, q⟩ := h m n (by omega) hmn hn h3 D
  obtain ⟨k', l', k1, l1, q'⟩ := w_bounded h3 (by omega) hn k l
  have g := (gain_one (n := n) h3).2 k' l' (by omega) (by omega)
  have res : (((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) : Nat) : Int) ≤ ((c + gain m n : Nat) : Int) := by
    rw [U_cast (by omega) (by omega), Int.natCast_add, ← hD]; omega
  exact_mod_cast res
end BookCrossing.Ratio
