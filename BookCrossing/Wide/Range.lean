import BookCrossing.Averaging
import BookCrossing.Square.Values
import BookCrossing.One.Order
/-!
# From a middle range of `n` to all `m ≤ n`

`range_all`: if the lower bound holds for all large `m` and `K m ≤ n ≤ m ^ 4`, then it holds for all `m ≤ n`. Larger `n` follow by deleting vertices, and for `n ≤ K m` the lower bound is known (`small_ratio`).
-/
namespace BookCrossing.Wide
open BookCrossing BookCrossing.Ratio

/-- the number of crossings of the construction -/
abbrev U (m n : Nat) : Nat := (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6)

/-- **Averaging**: from `n` to all larger numbers -/
theorem average_up {m n0 x y z : Nat} (h0 : 2 ≤ n0) (H : ∀ D : BookDrawing m n0 3, x * (n0 * (n0 - 1)) ≤ z * crossings D + y * (n0 * (n0 - 1))) :
    ∀ d : Nat, ∀ D : BookDrawing m (n0 + d) 3, x * ((n0 + d) * (n0 + d - 1)) ≤ z * crossings D + y * ((n0 + d) * (n0 + d - 1)) := by
  have key : ∀ d : Nat, ∀ D : BookDrawing (n0 + d) m 3, x * ((n0 + d) * (n0 + d - 1)) * 1 ≤ z * crossings D + y * ((n0 + d) * (n0 + d - 1)) * 1 := by
    intro d
    induction d with
    | zero =>
      intro D
      have h := H (Flag.other D)
      rw [Flag.crossings_other] at h
      rw [Nat.mul_one, Nat.mul_one]; exact h
    | succ d ih => intro D; exact averaging (m := n0 + d) (by omega) ih D
  intro d D
  have h := key d (Flag.other D)
  rwa [Flag.crossings_other, Nat.mul_one, Nat.mul_one] at h

/-- the numbers for `n = m ^ 4`; `p` is `m ^ 4` and `t = (m - 1) (m - 2) / 6` -/
theorem start_num {m p t s c C : Nat} (hm : 1 ≤ m) (hp : m * m * (m * m) = p) (hp2 : 4 ≤ p) (ht : 6 * t ≤ m * m) (hs : (p - 1) * (p - 2) ≤ 6 * s + 2)
    (h : 6 * (m * m) * (t * s) ≤ 6 * (m * m) * c + m * (p * p) + C * (m * m * p + p * p)) :
    m * m * t * (p * (p - 1)) ≤ 6 * (m * m) * c + (m + 3 + 4 * C) * (p * (p - 1)) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  have e1 : q + 2 - 1 = q + 1 := by omega
  have e2 : q + 2 - 2 = q := by omega
  rw [e1] at hs ⊢
  rw [e2] at hs
  have mm : 1 ≤ m * m := Nat.mul_le_mul hm hm
  have m1 : m ≤ m * m := Nat.le_mul_of_pos_left m hm
  have m2 : m * m ≤ q + 2 := by rw [← hp]; exact Nat.le_mul_of_pos_left _ mm
  -- `t s` for large `s`
  have a1 : m * m * t * ((q + 1) * q) ≤ 6 * (m * m) * (t * s) + 2 * (m * m * t) := by
    have := Nat.mul_le_mul_left (m * m * t) hs
    have e : m * m * t * (6 * s + 2) = 6 * (m * m) * (t * s) + 2 * (m * m * t) := by grind
    omega
  have a2 : 6 * (m * m * t) ≤ q + 2 := by
    have := Nat.mul_le_mul_left (m * m) ht
    have e : m * m * (6 * t) = 6 * (m * m * t) := by grind
    omega
  have a3 : m * m * t * ((q + 2) * (q + 1)) = m * m * t * ((q + 1) * q) + 2 * (m * m * t * (q + 1)) := by grind
  have a4 : 6 * (m * m * t * (q + 1)) ≤ (q + 2) * (q + 1) := by
    have := Nat.mul_le_mul_right (q + 1) a2
    have e : 6 * (m * m * t) * (q + 1) = 6 * (m * m * t * (q + 1)) := Nat.mul_assoc _ _ _
    omega
  have a5 : (q + 2) * (q + 2) = (q + 2) * (q + 1) + (q + 2) := by grind
  have a6 : m * ((q + 2) * (q + 2)) = m * ((q + 2) * (q + 1)) + m * (q + 2) := by rw [a5, Nat.mul_add]
  have a7 : m * (q + 2) ≤ (q + 2) * (q + 1) := by
    have : m ≤ q + 1 := by
      rcases (by omega : m = 1 ∨ 2 ≤ m) with r | r
      · omega
      · have := Nat.mul_le_mul_right m r; omega
    have := Nat.mul_le_mul_right (q + 2) this
    rw [Nat.mul_comm (q + 1)] at this; exact this
  have a8 : q + 2 ≤ (q + 2) * (q + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have a9 : m * m * (q + 2) ≤ 2 * ((q + 2) * (q + 1)) := by
    have := Nat.mul_le_mul_right (q + 2) m2
    omega
  have b1 : C * (m * m * (q + 2) + (q + 2) * (q + 2)) ≤ C * (4 * ((q + 2) * (q + 1))) := Nat.mul_le_mul_left _ (by omega)
  have e3 : (m + 3 + 4 * C) * ((q + 2) * (q + 1)) = m * ((q + 2) * (q + 1)) + 3 * ((q + 2) * (q + 1)) + C * (4 * ((q + 2) * (q + 1))) := by grind
  rw [e3]
  omega
/-- the numbers for `n ≥ m ^ 4` -/
theorem end_num {m n t s c C : Nat} (hs : 6 * s ≤ (n - 1) * (n - 2)) (h : m * m * t * (n * (n - 1)) ≤ 6 * (m * m) * c + (m + 3 + 4 * C) * (n * (n - 1))) :
    6 * (m * m) * (t * s) ≤ 6 * (m * m) * c + m * (n * n) + (3 + 4 * C) * (m * m * n + n * n) := by
  have a1 : (n - 1) * (n - 2) ≤ n * (n - 1) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have a2 := Nat.mul_le_mul_left (m * m * t) (Nat.le_trans hs a1)
  have e : m * m * t * (6 * s) = 6 * (m * m) * (t * s) := by grind
  have a3 : (m + 3 + 4 * C) * (n * (n - 1)) ≤ (m + 3 + 4 * C) * (n * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have e3 : (m + 3 + 4 * C) * (n * n) = m * (n * n) + (3 + 4 * C) * (n * n) := by grind
  have a4 : (3 + 4 * C) * (n * n) ≤ (3 + 4 * C) * (m * m * n + n * n) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  omega
/-- six times the number of crossings of the balanced word -/
theorem six_div (n : Nat) (hn : 2 ≤ n) : (n - 1) * (n - 2) ≤ 6 * ((n - 1) * (n - 2) / 6) + 2 := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 6 ∧ n = 6 * k + r + 2 := ⟨(n - 2) / 6, (n - 2) % 6, Nat.mod_lt _ (by decide), by omega⟩
  have e1 : 6 * k + r + 2 - 1 = 6 * k + r + 1 := by omega
  have e2 : 6 * k + r + 2 - 2 = 6 * k + r := by omega
  rw [e1, e2]
  have e : (6 * k + r + 1) * (6 * k + r) = 6 * (6 * (k * k) + 2 * (k * r) + k) + (r + 1) * r := by grind
  have h : ∀ r, r < 6 → (r + 1) * r % 6 ≤ 2 := by decide
  have := h r hr
  rw [e]; omega

/-- the bound for `U - c` from below -/
theorem lower_part {m n c : Nat} (e : m % 3 = 1) (hmn : m ≤ n) (hc : IsBookCrossingNumber m n 3 c) :
    6 * (m * m) * c + m * (n * n) ≤ 6 * (m * m) * U m n + 10 * (m * m * n + n * n) := by
  rcases (by omega : m = 1 ∨ 4 ≤ m) with h1 | h4
  · -- `m = 1`: no crossings
    subst h1
    have k := Nat.le_trans (hc.2 _) (Flag.drawing_crossings 1 n)
    have e0 : (1 - 1) * (1 - 2) / 6 * ((n - 1) * (n - 2) / 6) = 0 := by rw [show (1 - 1) * (1 - 2) / 6 = 0 from rfl, Nat.zero_mul]
    rw [e0] at k
    have : c = 0 := by omega
    subst this
    omega
  have k := crossing_number_one_mod_three_order m n c e h4 hc
  unfold U
  generalize (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) = u at *
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel] at k
  have pos : 0 < 2 * (2 * m + 1) := by omega
  refine Nat.le_of_mul_le_mul_left ?_ pos
  have k1 := Nat.mul_le_mul_left (m * m) k
  have s1 : m * m * ((2 * m + 1) * (2 * m + 1)) ≤ (2 * m + 1) * (3 * (m * m * (p + 2))) := by
    have := Nat.mul_le_mul_left (m * m * (2 * m + 1)) (by omega : 2 * m + 1 ≤ 3 * (p + 2))
    have e1 : m * m * (2 * m + 1) * (2 * m + 1) = m * m * ((2 * m + 1) * (2 * m + 1)) := Nat.mul_assoc _ _ _
    have e2 : m * m * (2 * m + 1) * (3 * (p + 2)) = (2 * m + 1) * (3 * (m * m * (p + 2))) := by grind
    omega
  have s2 : m * m * (p + 2) ≤ (2 * m + 1) * (m * m * (p + 2)) := Nat.le_mul_of_pos_left _ (by omega)
  generalize hX : m * m * (p + 2) = X at *
  grind

/-- the savings of bounded numbers of edges -/
theorem w_small {m n k l q : Nat} (hmn : m ≤ n) (hk : k ≤ q) (hl : l ≤ q) (h1 : 1 ≤ m) : (m : Int) * w m n k l ≤ ((q + q * q) * (n * n) : Nat) := by
  obtain ⟨s, t, e, e', _, hs, _, ht, _, h⟩ := w_eq m n
  have b1 := bonus_le e k
  have b2 := bonus_le e' l
  have sq : ∀ {x : Nat}, x ≤ q → (x : Int) * x ≤ q * q := fun g => Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have p1 : ∀ (x : Nat) (r : Int), r ≤ 1 → 0 ≤ ((m / 3 : Nat) : Int) * (x * x - r * x) := fun x r hr => by
    refine Int.mul_nonneg (by omega) ?_
    have := Int.mul_nonneg (by omega : 0 ≤ 1 - r) (by omega : (0 : Int) ≤ x)
    have : (0 : Int) ≤ x * x - x := by
      rcases x with _ | x
      · decide
      · have := Int.mul_nonneg (by omega : (0 : Int) ≤ x) (by omega : (0 : Int) ≤ x + 1); push_cast; grind
    grind
  have p2 := p1 k s hs
  have p3 := p1 l t ht
  have p4 := Int.mul_nonneg (by omega : (0 : Int) ≤ k) (by omega : (0 : Int) ≤ l)
  have k1 := Int.mul_le_mul_of_nonneg_left (by omega : (k : Int) ≤ q) (by omega : (0 : Int) ≤ (n / 3 : Nat))
  have k2 := Int.mul_le_mul_of_nonneg_left (by omega : (l : Int) ≤ q) (by omega : (0 : Int) ≤ (n / 3 : Nat))
  have k3 := Int.mul_le_mul_of_nonneg_right (by omega : 3 * ((n / 3 : Nat) : Int) ≤ n) (by omega : (0 : Int) ≤ q)
  have w1 : w m n k l ≤ q * n + q * q := by
    rw [h]
    have s1 := sq hk
    have s2 := sq hl
    have := Int.mul_nonneg (by omega : (0 : Int) ≤ q) (by omega : (0 : Int) ≤ n)
    grind
  have w2 := Int.mul_le_mul_of_nonneg_left w1 (by omega : (0 : Int) ≤ m)
  have w3 : m * (q * n + q * q) ≤ (q + q * q) * (n * n) := by
    have g1 := Nat.mul_le_mul_right (q * n) hmn
    have g2 := Nat.mul_le_mul hmn (Nat.le_mul_of_pos_right (q * q) (by omega : 0 < n))
    have e1 : n * (q * n) = q * (n * n) := Nat.mul_left_comm _ _ _
    have e2 : n * (q * q * n) = q * q * (n * n) := Nat.mul_left_comm _ _ _
    rw [Nat.mul_add, Nat.add_mul]; omega
  have w4 := Int.ofNat_le.2 w3
  push_cast at w4 ⊢
  exact Int.le_trans w2 w4
/-- **The lower bound for bounded `n / m`**: the error is at most a constant times `n ^ 2 / m` -/
theorem small_ratio (K : Nat) : ∃ N Q : Nat, ∀ m n : Nat, N ≤ m → m ≤ n → n ≤ K * m → m % 3 = 1 → ∀ D : BookDrawing m n 3, m * U m n ≤ m * crossings D + Q * (n * n) := by
  obtain ⟨N, h⟩ := Stable.lower_ratio K
  refine ⟨N + 3 * K + 4, K + 1 + (K + 1) * (K + 1), fun m n hm hmn hn e D => ?_⟩
  obtain ⟨k, l, g⟩ := h m n (by omega) hmn hn e D
  obtain ⟨k', l', k1, l1, g'⟩ := w_bounded e (by omega) hn k l
  have s := w_small hmn k1 l1 (by omega)
  have t := Int.mul_le_mul_of_nonneg_left (Int.le_trans g (Int.add_le_add_left g' _)) (Int.natCast_nonneg m)
  rw [← U_cast (by omega) (by omega), Int.mul_add] at t
  refine Int.ofNat_le.1 ?_
  rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
  exact Int.le_trans t (Int.add_le_add_left s _)

/-- **From a middle range to all `m ≤ n`** -/
theorem range_all (core : ∃ C N K : Nat, ∀ m n : Nat, N ≤ m → K * m ≤ n → n ≤ m * m * (m * m) → m % 3 = 1 → ∀ D : BookDrawing m n 3,
      6 * (m * m) * U m n ≤ 6 * (m * m) * crossings D + m * (n * n) + C * (m * m * n + n * n)) :
    ∃ C : Nat, ∀ m n c : Nat, m % 3 = 1 → m ≤ n → IsBookCrossingNumber m n 3 c →
      6 * (m * m) * U m n ≤ 6 * (m * m) * c + m * (n * n) + C * (m * m * n + n * n) ∧ 6 * (m * m) * c + m * (n * n) ≤ 6 * (m * m) * U m n + C * (m * m * n + n * n) := by
  obtain ⟨C, N, K, core⟩ := core
  obtain ⟨N0, Q, low⟩ := small_ratio K
  obtain ⟨M, hM⟩ : ∃ M, M = N + N0 + K + 4 := ⟨_, rfl⟩
  refine ⟨13 + 4 * C + 6 * Q * K + 6 * (M * M * (M * M)), fun m n c e hmn hc => ⟨?_, ?_⟩⟩
  · have mono : ∀ x, x ≤ 13 + 4 * C + 6 * Q * K + 6 * (M * M * (M * M)) → x * (m * m * n + n * n) ≤ (13 + 4 * C + 6 * Q * K + 6 * (M * M * (M * M))) * (m * m * n + n * n) := fun x h => Nat.mul_le_mul_right _ h
    by_cases hm : M ≤ m
    · obtain ⟨D, hD⟩ := hc.1
      have mm : m ≤ m * m := Nat.le_mul_of_pos_left m (by omega)
      by_cases g1 : K * m ≤ n
      · by_cases g2 : n ≤ m * m * (m * m)
        · have k := core m n (by omega) g1 g2 e D
          have := mono C (by omega)
          rw [hD] at k
          omega
        · -- large `n`
          generalize hp : m * m * (m * m) = p at *
          have p4 : 4 ≤ p := by rw [← hp]; have := Nat.mul_le_mul mm mm; have := Nat.mul_le_mul (by omega : 2 ≤ m) (by omega : 2 ≤ m); omega
          have kp : K * m ≤ p := by
            rw [← hp]
            have h1 : K * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
            exact Nat.le_trans h1 (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega)))
          have t6 : 6 * ((m - 1) * (m - 2) / 6) ≤ m * m := Nat.le_trans (Nat.mul_div_le _ _) (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
          have start : ∀ D' : BookDrawing m p 3, m * m * ((m - 1) * (m - 2) / 6) * (p * (p - 1)) ≤ 6 * (m * m) * crossings D' + (m + 3 + 4 * C) * (p * (p - 1)) := fun D' =>
            start_num (s := (p - 1) * (p - 2) / 6) (by omega) hp p4 t6 (six_div p (by omega)) (core m p (by omega) kp (Nat.le_of_eq hp.symm) e D')
          obtain ⟨d, rfl⟩ : ∃ d, n = p + d := ⟨n - p, by omega⟩
          have k := average_up (by omega) start d D
          rw [hD] at k
          have k2 := end_num (s := (p + d - 1) * (p + d - 2) / 6) (Nat.mul_div_le _ _) k
          have := mono (3 + 4 * C) (by omega)
          unfold U
          omega
      · -- `n / m` is bounded
        have k := Nat.mul_le_mul_left (6 * m) (low m n (by omega) hmn (by omega) e D)
        have k3 : 6 * m * (Q * (n * n)) ≤ 6 * Q * K * (m * m * n) := by
          have := Nat.mul_le_mul_left (6 * Q * (m * n)) (by omega : n ≤ K * m)
          have e1 : 6 * Q * (m * n) * n = 6 * m * (Q * (n * n)) := by grind
          have e2 : 6 * Q * (m * n) * (K * m) = 6 * Q * K * (m * m * n) := by grind
          omega
        have k4 := mono (6 * Q * K) (by omega)
        have e1 : ∀ x, 6 * m * (m * x) = 6 * (m * m) * x := fun x => by grind
        rw [hD, Nat.mul_add, e1, e1] at k
        rw [Nat.mul_add] at k4
        omega
    · -- small `m`
      have h1 : m * m ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
      have h4 : (m - 1) * (m - 2) / 6 ≤ m * m := Nat.le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
      have h5 : (n - 1) * (n - 2) / 6 ≤ n * n := Nat.le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
      have h6 : 6 * (m * m) * U m n ≤ 6 * (M * M) * (M * M * (n * n)) := Nat.mul_le_mul (Nat.mul_le_mul_left 6 h1) (Nat.mul_le_mul (Nat.le_trans h4 h1) h5)
      have h7 : 6 * (M * M) * (M * M * (n * n)) = 6 * (M * M * (M * M)) * (n * n) := by grind
      have k4 := mono (6 * (M * M * (M * M))) (by omega)
      rw [Nat.mul_add] at k4
      omega
  · have k := lower_part e hmn hc
    have k4 : 10 * (m * m * n + n * n) ≤ (13 + 4 * C + 6 * Q * K + 6 * (M * M * (M * M))) * (m * m * n + n * n) := Nat.mul_le_mul_right _ (by omega)
    omega
end BookCrossing.Wide
