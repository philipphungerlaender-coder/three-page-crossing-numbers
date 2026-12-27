import BookCrossing.Order.Positive
/-! # Vertices on a circle and the signed crossing of two chords -/
namespace BookCrossing.Order

/-- An order of `m` a-vertices and `n` b-vertices on a circle. We walk around the circle again and again, so there is a vertex at every position `t = 0, 1, 2, …`, and `t + (m + n)` is the same vertex as `t`.
`c t` and `d t` are the numbers of a-vertices and b-vertices before the position `t`, and `pa a` and `pb b` are the positions of the a-vertex and the b-vertex with the numbers `a` and `b`. -/
structure Circ (m n : Nat) where
  c : Nat → Nat
  d : Nat → Nat
  pa : Nat → Nat
  pb : Nat → Nat
  tot : ∀ t, c t + d t = t
  step : ∀ t, (c (t + 1) = c t + 1 ∧ pa (c t) = t) ∨ (d (t + 1) = d t + 1 ∧ pb (d t) = t)
  c_pa : ∀ a, c (pa a) = a ∧ c (pa a + 1) = a + 1
  d_pb : ∀ b, d (pb b) = b ∧ d (pb b + 1) = b + 1
  c_per : ∀ t, c (t + (m + n)) = c t + m

namespace Circ
variable {m n : Nat} (K : Circ m n)
theorem d_per (t : Nat) : K.d (t + (m + n)) = K.d t + n := by
  have := K.tot t; have := K.tot (t + (m + n)); have := K.c_per t; omega
theorem c_mono {t t' : Nat} (h : t ≤ t') : K.c t ≤ K.c t' := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step t' _ ih =>
    have := K.tot t'; have := K.tot (t' + 1)
    rcases K.step t' with h | h <;> (show K.c t ≤ K.c (t' + 1)) <;> omega
theorem d_mono {t t' : Nat} (h : t ≤ t') : K.d t ≤ K.d t' := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step t' _ ih =>
    have := K.tot t'; have := K.tot (t' + 1)
    rcases K.step t' with h | h <;> (show K.d t ≤ K.d (t' + 1)) <;> omega
/-- the a-vertex `a` comes before the position `t` -/
theorem pa_lt {a t : Nat} : K.pa a < t ↔ a < K.c t := by
  constructor
  · intro h; have := K.c_mono h; have := (K.c_pa a).2; simp only [Nat.succ_eq_add_one] at *; omega
  · intro h
    rcases Nat.lt_or_ge (K.pa a) t with h1 | h1
    · exact h1
    · have := K.c_mono h1; have := (K.c_pa a).1; omega
theorem pb_lt {b t : Nat} : K.pb b < t ↔ b < K.d t := by
  constructor
  · intro h; have := K.d_mono h; have := (K.d_pb b).2; simp only [Nat.succ_eq_add_one] at *; omega
  · intro h
    rcases Nat.lt_or_ge (K.pb b) t with h1 | h1
    · exact h1
    · have := K.d_mono h1; have := (K.d_pb b).1; omega
theorem pa_mono {a a' : Nat} : K.pa a < K.pa a' ↔ a < a' := by rw [K.pa_lt, (K.c_pa a').1]
theorem pb_mono {b b' : Nat} : K.pb b < K.pb b' ↔ b < b' := by rw [K.pb_lt, (K.d_pb b').1]
theorem pa_ne_pb (a b : Nat) : K.pa a ≠ K.pb b := fun h => by
  have h1 := K.c_pa a
  have h2 := K.d_pb b
  have h3 := K.tot (K.pa a)
  have h4 := K.tot (K.pa a + 1)
  rw [h] at h1 h3 h4
  omega
theorem pa_per (a : Nat) : K.pa (a + m) = K.pa a + (m + n) := by
  have h1 := K.c_pa a
  have h2 := K.c_per (K.pa a)
  have h3 := K.c_per (K.pa a + 1)
  have h4 := K.tot (K.pa a + (m + n))
  have h5 := K.tot (K.pa a + (m + n) + 1)
  rw [show K.pa a + 1 + (m + n) = K.pa a + (m + n) + 1 by omega] at h3
  rcases K.step (K.pa a + (m + n)) with h | h
  · rw [h2, h1.1] at h; exact h.2
  · omega
theorem pb_per (b : Nat) : K.pb (b + n) = K.pb b + (m + n) := by
  have h1 := K.d_pb b
  have h2 := K.d_per (K.pb b)
  have h3 := K.d_per (K.pb b + 1)
  have h4 := K.tot (K.pb b + (m + n))
  have h5 := K.tot (K.pb b + (m + n) + 1)
  rw [show K.pb b + 1 + (m + n) = K.pb b + (m + n) + 1 by omega] at h3
  rcases K.step (K.pb b + (m + n)) with h | h
  · omega
  · rw [h2, h1.1] at h; exact h.2

/-- Twice the signed crossing of the chords `a b` and `a' b'`. If the four vertices are different, then this is `± 2` if the chords cross and `0` otherwise. -/
def J (a b a' b' : Nat) : Int := tt (K.pa a) (K.pa a') - tt (K.pa a) (K.pb b') - tt (K.pb b) (K.pa a') + tt (K.pb b) (K.pb b')
theorem tt_pa (a a' : Nat) : tt (K.pa a) (K.pa a') = tt a a' := by simp only [tt, K.pa_mono]
theorem tt_pb (b b' : Nat) : tt (K.pb b) (K.pb b') = tt b b' := by simp only [tt, K.pb_mono]
end Circ
theorem tt_symm (j l : Nat) : tt l j = - tt j l := by unfold tt; split <;> split <;> omega
theorem tt_self (j : Nat) : tt j j = 0 := by unfold tt; split <;> omega
theorem Circ.J_symm {m n : Nat} (K : Circ m n) (a b a' b' : Nat) : K.J a' b' a b = - K.J a b a' b' := by
  unfold J
  rw [tt_symm (K.pa a) (K.pa a'), tt_symm (K.pa a) (K.pb b'), tt_symm (K.pb b) (K.pa a'), tt_symm (K.pb b) (K.pb b')]; omega
end BookCrossing.Order
