import BookCrossing.Order.Descent
/-! # The potential of a family of polynomials

For a family `u` and a polynomial `h`, every vertex has a jump, a polynomial that is divisible by the linear factor of the vertex, and the sum of all jumps is `0`. `R t` is the sum of the jumps before the position `t`. -/
namespace BookCrossing.Order
section
variable (m n X : Nat) (u : Nat → Nat → Int → Int → Int) (h : Int → Int → Int)
/-- the jump at an a-vertex -/
def dA (a : Nat) (y v : Int) : Int := (y - a) * S n fun b => (v - X * b) * (h a (X * b) * u a b y v)
/-- the jump at a b-vertex -/
def dB (b : Nat) (y v : Int) : Int := - ((v - X * b) * S m fun a => (y - a) * (h a (X * b) * u a b y v))
end
/-- the sum of the jumps before the position `t` -/
def Circ.R {m n : Nat} (K : Circ m n) (X : Nat) (u : Nat → Nat → Int → Int → Int) (h : Int → Int → Int) (t : Nat) (y v : Int) : Int :=
  S (K.c t) (fun a => dA n X u h (a % m) y v) + S (K.d t) fun b => dB m X u h (b % n) y v

theorem S_mod (F : Nat → Int) (m : Nat) {k : Nat} (hk : k ≤ m) : S k (fun i => F (i % m)) = S k F :=
  S_congr fun i hi => by rw [Nat.mod_eq_of_lt (by omega)]
theorem S_mod_add (F : Nat → Int) (m k : Nat) : S (k + m) (fun i => F (i % m)) = S k (fun i => F (i % m)) + S m F := by
  rw [Nat.add_comm, S_append, S_mod F m (Nat.le_refl m), S_ext (G := fun i => F (i % m)) (fun i => by rw [Nat.add_mod_left]) k]; omega

variable {m n p d X : Nat} {u : Nat → Nat → Int → Int → Int} {h : Int → Int → Int} (K : Circ m n)
theorem jumps_total (X : Nat) (u : Nat → Nat → Int → Int → Int) (h : Int → Int → Int) (m n : Nat) (y v : Int) :
    S m (fun a => dA n X u h a y v) + S n (fun b => dB m X u h b y v) = 0 := by
  have h1 : S m (fun a => dA n X u h a y v) = S m fun a => S n fun b => (y - a) * ((v - X * b) * (h a (X * b) * u a b y v)) :=
    S_ext (fun a => (S_mul _ _ _).symm) m
  have h2 : S n (fun b => dB m X u h b y v) = S n fun b => (-1) * S m fun a => (y - a) * ((v - X * b) * (h a (X * b) * u a b y v)) :=
    S_ext (fun b => by
      unfold dB
      rw [← S_mul, S_ext (G := fun a => (y - a) * ((v - X * b) * (h a (X * b) * u a b y v))) fun a => by grind]; omega) n
  rw [h1, h2, S_mul, S_comm]; omega
namespace Circ
theorem zero : K.c 0 = 0 ∧ K.d 0 = 0 := by have := K.tot 0; omega
theorem R_per (t : Nat) (y v : Int) : K.R X u h (t + (m + n)) y v = K.R X u h t y v := by
  unfold R
  rw [K.c_per, K.d_per, S_mod_add (fun a => dA n X u h a y v), S_mod_add (fun b => dB m X u h b y v)]
  have := jumps_total X u h m n y v
  omega
theorem R_per_mul (t : Nat) (y v : Int) : ∀ k : Nat, K.R X u h (t + (m + n) * k) y v = K.R X u h t y v
  | 0 => rfl
  | k + 1 => by rw [Nat.mul_succ, ← Nat.add_assoc, R_per, R_per_mul t y v k]
theorem R_a {t : Nat} (ht : c K (t + 1) = K.c t + 1) (y v : Int) : K.R X u h (t + 1) y v = K.R X u h t y v + dA n X u h (K.c t % m) y v := by
  have h1 : K.d (t + 1) = K.d t := by have := K.tot t; have := K.tot (t + 1); omega
  unfold R
  rw [ht, h1, S_succ]; omega
theorem R_b {t : Nat} (ht : K.d (t + 1) = K.d t + 1) (y v : Int) : K.R X u h (t + 1) y v = K.R X u h t y v + dB m X u h (K.d t % n) y v := by
  have h1 : K.c (t + 1) = K.c t := by have := K.tot t; have := K.tot (t + 1); omega
  unfold R
  rw [ht, h1, S_succ]; omega
theorem pa_mod (a : Nat) : K.pa a = K.pa (a % m) + (m + n) * (a / m) := by
  have key : ∀ k r : Nat, K.pa (r + m * k) = K.pa r + (m + n) * k := by
    intro k r
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, K.pa_per, ih, Nat.mul_succ]; omega
  rw [← key, Nat.mod_add_div]
theorem pb_mod (b : Nat) : K.pb b = K.pb (b % n) + (m + n) * (b / n) := by
  have key : ∀ k r : Nat, K.pb (r + n * k) = K.pb r + (m + n) * k := by
    intro k r
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, K.pb_per, ih, Nat.mul_succ]; omega
  rw [← key, Nat.mod_add_div]
end Circ

/-- the family consists of polynomials of degree less than `p` and `d + 1` -/
def Fpoly (m n p d : Nat) (u : Nat → Nat → Int → Int → Int) : Prop := ∀ a b, a < m → b < n → Q2 p (d + 1) (u a b)
theorem Fpoly.right (hu : Fpoly m n p d u) (hm : 0 < m) (hn : 0 < n) (t : Nat) (y : Int) : P1 (d + 2) fun v => K.R X u h t y v := by
  unfold Circ.R
  refine P1.add (P1.sum fun a _ => ?_) (P1.sum fun b _ => ?_)
  · unfold dA
    exact (P1.sum fun b hb => (((hu _ b (Nat.mod_lt a hm) hb).right y).smul _).lin _).smul _
  · unfold dB
    exact ((P1.sum fun a ha => ((((hu a _ ha (Nat.mod_lt b hn)).right y).smul _).smul _)).lin _).neg
theorem Fpoly.left (hu : Fpoly m n p d u) (hm : 0 < m) (hn : 0 < n) (t : Nat) (v : Int) : P1 (p + 1) fun y => K.R X u h t y v := by
  unfold Circ.R
  refine P1.add (P1.sum fun a _ => ?_) (P1.sum fun b _ => ?_)
  · unfold dA
    exact (P1.sum fun b hb => ((((hu _ b (Nat.mod_lt a hm) hb).left v).smul _).smul _)).lin _
  · unfold dB
    exact ((P1.sum fun a ha => (((hu a _ ha (Nat.mod_lt b hn)).left v).smul _).lin _).smul _).neg

/-- `u` lies in the radical of the skew-symmetric form -/
def Rad (K : Circ m n) (p d X : Nat) (u : Nat → Nat → Int → Int → Int) : Prop :=
  ∀ h, Q2 p (d + 1) h → ∀ a' b', a' < m → b' < n →
    S m (fun a => S n fun b => K.J a b a' b' * ((((a : Int) - a') * ((X : Int) * b - X * b')) * (u a b a' (X * b') * h a (X * b)))) = 0
theorem S_cut (F : Nat → Int) (k : Nat) : ∀ m, k ≤ m → S m (fun a => (if a < k then 1 else -1) * F a) = 2 * S k F - S m F
  | 0, h => by obtain rfl : k = 0 := by omega
               rfl
  | m + 1, h => by
    rw [S_succ, S_succ]
    by_cases e : k = m + 1
    · subst e
      rw [ite_eq_left (by omega), S_congr (G := F) fun a ha => by rw [ite_eq_left (by omega)]; omega, S_succ]; omega
    · rw [S_cut F k m (by omega), ite_eq_right (by omega)]; omega
/-- For `u` in the radical, the potentials at the two ends of a chord have the same value at the marks of the chord. -/
theorem Rad.ends {K : Circ m n} (hu : Rad K p d X u) (hh : Q2 p (d + 1) h) {a' b' : Nat} (ha' : a' < m) (hb' : b' < n) :
    K.R X u h (K.pa a') a' (X * b') = K.R X u h (K.pb b') a' (X * b') := by
  have h0 := hu h hh a' b' ha' hb'
  have h1 : K.c (K.pb b') ≤ m := by
    have h2 : K.pb b' < 0 + (m + n) := K.pb_lt.2 (by rw [K.d_per, K.zero.2]; omega)
    have h3 := K.c_mono (Nat.le_of_lt h2)
    rw [K.c_per, K.zero.1] at h3; omega
  have h2 : K.d (K.pa a') ≤ n := by
    have h2 : K.pa a' < 0 + (m + n) := K.pa_lt.2 (by rw [K.c_per, K.zero.1]; omega)
    have h3 := K.d_mono (Nat.le_of_lt h2)
    rw [K.d_per, K.zero.2] at h3; omega
  have e : ∀ a b : Nat, K.J a b a' b' * ((((a : Int) - a') * ((X : Int) * b - X * b')) * (u a b a' (X * b') * h a (X * b)))
      = (tt a a' - tt (K.pa a) (K.pb b')) * (((a' : Int) - a) * ((X * b' - X * b) * (h a (X * b) * u a b a' (X * b'))))
        + (tt (K.pb b) (K.pa a') - tt b b') * ((-1) * ((X * b' - X * b) * (((a' : Int) - a) * (h a (X * b) * u a b a' (X * b'))))) := fun a b => by
    unfold Circ.J; rw [K.tt_pa, K.tt_pb]; grind
  simp only [e, S_add] at h0
  rw [S_comm (fun a b => (tt (K.pb b) (K.pa a') - tt b b') * _)] at h0
  simp only [S_mul] at h0
  -- the two sums over the jumps
  have h3 : S m (fun a => (tt a a' - tt (K.pa a) (K.pb b')) * (((a' : Int) - a) * S n fun b => (X * b' - X * b) * (h a (X * b) * u a b a' (X * b'))))
      = 2 * S a' (fun a => dA n X u h a a' (X * b')) - 2 * S (K.c (K.pb b')) (fun a => dA n X u h a a' (X * b')) := by
    have h4 : ∀ a, (tt a a' - tt (K.pa a) (K.pb b')) * (((a' : Int) - a) * S n fun b => (X * b' - X * b) * (h a (X * b) * u a b a' (X * b')))
        = (if a < a' then 1 else -1) * dA n X u h a a' (X * b') - (if a < K.c (K.pb b') then 1 else -1) * dA n X u h a a' (X * b') := fun a => by
      have h5 : tt (K.pa a) (K.pb b') = if a < K.c (K.pb b') then 1 else -1 := by
        have := K.pa_ne_pb a b'
        unfold tt
        by_cases h6 : a < K.c (K.pb b')
        · rw [ite_eq_left h6, ite_eq_left (K.pa_lt.2 h6)]
        · have h7 := mt K.pa_lt.1 h6
          rw [ite_eq_right h6, ite_eq_right h7, ite_eq_left (by omega)]
      rw [h5]
      show _ * dA n X u h a a' (X * b') = _
      by_cases h6 : a = a'
      · subst h6
        have : dA n X u h a a (X * b') = 0 := by unfold dA; simp
        rw [this]; simp
      · have h7 : tt a a' = if a < a' then 1 else -1 := by unfold tt; split <;> first | rfl | exact ite_eq_left (by omega)
        rw [h7]; grind
    rw [S_ext h4, S_sub, S_cut _ _ _ (Nat.le_of_lt ha'), S_cut _ _ _ h1]; omega
  have h3' : S n (fun b => (tt (K.pb b) (K.pa a') - tt b b') * ((-1) * ((X * b' - X * b) * S m fun a => ((a' : Int) - a) * (h a (X * b) * u a b a' (X * b')))))
      = 2 * S (K.d (K.pa a')) (fun b => dB m X u h b a' (X * b')) - 2 * S b' (fun b => dB m X u h b a' (X * b')) := by
    have h4 : ∀ b, (tt (K.pb b) (K.pa a') - tt b b') * ((-1) * ((X * b' - X * b) * S m fun a => ((a' : Int) - a) * (h a (X * b) * u a b a' (X * b'))))
        = (if b < K.d (K.pa a') then 1 else -1) * dB m X u h b a' (X * b') - (if b < b' then 1 else -1) * dB m X u h b a' (X * b') := fun b => by
      have h5 : tt (K.pb b) (K.pa a') = if b < K.d (K.pa a') then 1 else -1 := by
        have := K.pa_ne_pb a' b
        unfold tt
        by_cases h6 : b < K.d (K.pa a')
        · rw [ite_eq_left h6, ite_eq_left (K.pb_lt.2 h6)]
        · have h7 := mt K.pb_lt.1 h6
          rw [ite_eq_right h6, ite_eq_right h7, ite_eq_left (by omega)]
      have h8 : (-1) * ((X * b' - X * b) * S m fun a => ((a' : Int) - a) * (h a (X * b) * u a b a' (X * b'))) = dB m X u h b a' (X * b') := by unfold dB; omega
      rw [h5, h8]
      by_cases h6 : b = b'
      · subst h6
        have : dB m X u h b a' (X * b) = 0 := by unfold dB; simp
        rw [this]; simp
      · have h7 : tt b b' = if b < b' then 1 else -1 := by unfold tt; split <;> first | rfl | exact ite_eq_left (by omega)
        rw [h7]; grind
    rw [S_ext h4, S_sub, S_cut _ _ _ (Nat.le_of_lt hb'), S_cut _ _ _ h2]; omega
  rw [h3, h3'] at h0
  unfold Circ.R
  rw [(K.c_pa a').1, (K.d_pb b').1, S_mod (fun a => dA n X u h a a' (X * b')) m (Nat.le_of_lt ha'), S_mod (fun a => dA n X u h a a' (X * b')) m h1,
    S_mod (fun b => dB m X u h b a' (X * b')) n h2, S_mod (fun b => dB m X u h b a' (X * b')) n (Nat.le_of_lt hb')]
  omega
end BookCrossing.Order
