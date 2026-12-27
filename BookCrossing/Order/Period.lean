import BookCrossing.Order.Arcs
/-! # The conditions for all arcs follow from the conditions for the two arcs of every chord -/
namespace BookCrossing.Order
variable {m n p d X : Nat} {u : Nat → Nat → Int → Int → Int} {K : Circ m n}

theorem Circ.c_per_mul (K : Circ m n) (t : Nat) : ∀ k, K.c (t + (m + n) * k) = K.c t + m * k
  | 0 => rfl
  | k + 1 => by rw [Nat.mul_succ, ← Nat.add_assoc, K.c_per, K.c_per_mul t k, Nat.mul_succ]; omega
theorem Circ.d_per_mul (K : Circ m n) (t : Nat) : ∀ k, K.d (t + (m + n) * k) = K.d t + n * k
  | 0 => rfl
  | k + 1 => by rw [Nat.mul_succ, ← Nat.add_assoc, K.d_per, K.d_per_mul t k, Nat.mul_succ]; omega
theorem arcD_per (s r t : Nat) : arcD K X (s + (m + n) * t) (r + (m + n) * t) = arcD K X s r := by
  funext y v
  unfold arcD
  rw [show s + (m + n) * t + 1 = s + 1 + (m + n) * t by omega, K.c_per_mul, K.c_per_mul, K.d_per_mul, K.d_per_mul]
  have h1 : (fun e => ((K.c (s + 1) + m * t + e) % m : Nat)) = fun e => (((K.c (s + 1) + e) % m : Nat)) := funext fun e => by
    rw [show K.c (s + 1) + m * t + e = K.c (s + 1) + e + m * t by omega, Nat.add_mul_mod_self_left]
  have h2 : (fun e => ((K.d (s + 1) + n * t + e) % n : Nat)) = fun e => (((K.d (s + 1) + e) % n : Nat)) := funext fun e => by
    rw [show K.d (s + 1) + n * t + e = K.d (s + 1) + e + n * t by omega, Nat.add_mul_mod_self_left]
  have h1' : (fun e => (((K.c (s + 1) + m * t + e) % m : Nat) : Int)) = fun e => (((K.c (s + 1) + e) % m : Nat) : Int) := funext fun e => congrArg _ (congrFun h1 e)
  have h2' : (fun e => (X : Int) * ((K.d (s + 1) + n * t + e) % n : Nat)) = fun e => (X : Int) * ((K.d (s + 1) + e) % n : Nat) := funext fun e => congrArg (fun k : Nat => (X : Int) * k) (congrFun h2 e)
  rw [h1', h2', Nat.add_sub_add_right, Nat.add_sub_add_right]
theorem arcCond_per {s r : Nat} (h : ArcCond K p d X u s r) (t : Nat) : ArcCond K p d X u (s + (m + n) * t) (r + (m + n) * t) := by
  intro k k' hk hk'
  rw [show s + (m + n) * t + 1 = s + 1 + (m + n) * t by omega, K.c_per_mul, K.c_per_mul, Nat.add_sub_add_right] at hk
  rw [show s + (m + n) * t + 1 = s + 1 + (m + n) * t by omega, K.d_per_mul, K.d_per_mul, Nat.add_sub_add_right] at hk'
  rw [arcD_per, show r + (m + n) * t + 1 = r + 1 + (m + n) * t by omega, K.c_per_mul, K.d_per_mul,
    show K.c (r + 1) + m * t + k = K.c (r + 1) + k + m * t by omega, show K.d (r + 1) + n * t + k' = K.d (r + 1) + k' + n * t by omega,
    Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, K.R_per_mul]
  exact h k k' hk hk'
/-- the number of turns -/
theorem turns {L x y t t' : Nat} (hx : x < L) (hy : y < L) (h : x + L * t < y + L * t') (h' : y + L * t' < x + L * t + L) :
    y + L * t' = (if x < y then y else y + L) + L * t := by
  rcases Nat.lt_trichotomy t t' with h1 | h1 | h1
  · by_cases h2 : t' = t + 1
    · subst h2
      rw [Nat.mul_succ] at *
      rw [ite_eq_right (by omega)]; omega
    · have := Nat.mul_le_mul_left L (show t + 2 ≤ t' by omega)
      rw [Nat.mul_add] at this; omega
  · subst h1; rw [ite_eq_left (by omega)]
  · have := Nat.mul_le_mul_left L (show t' + 1 ≤ t from h1)
    rw [Nat.mul_succ] at this; omega
theorem arc_shift {σ a b t s r : Nat} (h : K.ia σ a b < p → K.jb σ a b < d + 1 → ArcCond K p d X u (K.st σ a b) (K.en σ a b))
    (h1 : s = K.st σ a b + (m + n) * t) (h2 : r = K.en σ a b + (m + n) * t) (hi : K.c r - K.c (s + 1) < p) (hj : K.d r - K.d (s + 1) < d + 1) : ArcCond K p d X u s r := by
  subst h1 h2
  rw [show K.st σ a b + (m + n) * t + 1 = K.st σ a b + 1 + (m + n) * t by omega, K.c_per_mul, K.c_per_mul, Nat.add_sub_add_right] at hi
  rw [show K.st σ a b + (m + n) * t + 1 = K.st σ a b + 1 + (m + n) * t by omega, K.d_per_mul, K.d_per_mul, Nat.add_sub_add_right] at hj
  exact arcCond_per (h hi hj) t
theorem allArcs (hp : p ≤ m) (hn : d + 1 ≤ n) (h : ∀ σ a b, σ < 2 → a < m → b < n → K.ia σ a b < p → K.jb σ a b < d + 1 → ArcCond K p d X u (K.st σ a b) (K.en σ a b)) : AllArcs K p d X u := by
  intro s r hsr hk hi hj
  have t1 := K.tot s
  have t2 := K.tot (s + 1)
  have t3 := K.tot r
  have t4 := K.tot (r + 1)
  have mc := K.c_mono (show s + 1 ≤ r by omega)
  have md := K.d_mono (show s + 1 ≤ r by omega)
  have hm : 0 < m := by omega
  have hn' : 0 < n := by omega
  rcases K.step s with h1 | h1
  · rcases K.step r with h2 | h2
    · omega
    · have e1 := K.pa_mod (K.c s)
      have e2 := K.pb_mod (K.d r)
      rw [h1.2] at e1
      rw [h2.2] at e2
      have ha := Nat.mod_lt (K.c s) hm
      have hb := Nat.mod_lt (K.d r) hn'
      have e3 := turns (K.pa_bound ha) (K.pb_bound hb) (t := K.c s / m) (t' := K.d r / n) (by omega) (by omega)
      exact arc_shift (h 0 _ _ (by omega) ha hb) e1 (e2.trans e3) hi hj
  · rcases K.step r with h2 | h2
    · have e1 := K.pb_mod (K.d s)
      have e2 := K.pa_mod (K.c r)
      rw [h1.2] at e1
      rw [h2.2] at e2
      have hb := Nat.mod_lt (K.d s) hn'
      have ha := Nat.mod_lt (K.c r) hm
      have e3 := turns (K.pb_bound hb) (K.pa_bound ha) (t := K.d s / n) (t' := K.c r / m) (by omega) (by omega)
      exact arc_shift (h 1 _ _ (by omega) ha hb) e1 (e2.trans e3) hi hj
    · omega
end BookCrossing.Order
