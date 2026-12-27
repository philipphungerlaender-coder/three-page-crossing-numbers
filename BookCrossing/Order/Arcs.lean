import BookCrossing.Order.Coef
/-! # The two arcs of a chord

The arc with the number `0` of the chord `a b` starts at `a` and ends at `b`, and the arc with the number `1` starts at `b` and ends at `a`. -/
namespace BookCrossing.Order
namespace Circ
variable {m n : Nat} (K : Circ m n)
/-- the position where the arc starts -/
def st (σ a b : Nat) : Nat := if σ = 0 then K.pa a else K.pb b
/-- the position where the arc ends -/
def en (σ a b : Nat) : Nat := if σ = 0 then (if K.pa a < K.pb b then K.pb b else K.pb b + (m + n)) else if K.pb b < K.pa a then K.pa a else K.pa a + (m + n)
/-- the number of a-vertices inside an arc -/
def ia (σ a b : Nat) : Nat := K.c (K.en σ a b) - K.c (K.st σ a b + 1)
/-- the number of b-vertices inside an arc -/
def jb (σ a b : Nat) : Nat := K.d (K.en σ a b) - K.d (K.st σ a b + 1)

theorem pa_bound {a : Nat} (ha : a < m) : K.pa a < m + n := by
  have : K.pa a < 0 + (m + n) := K.pa_lt.2 (by rw [K.c_per, K.zero.1]; omega)
  omega
theorem pb_bound {b : Nat} (hb : b < n) : K.pb b < m + n := by
  have : K.pb b < 0 + (m + n) := K.pb_lt.2 (by rw [K.d_per, K.zero.2]; omega)
  omega
theorem st_lt_en {σ a b : Nat} (ha : a < m) (hb : b < n) : K.st σ a b < K.en σ a b := by
  have h1 := K.pa_bound ha
  have h2 := K.pb_bound hb
  have h3 := K.pa_ne_pb a b
  unfold st en
  split <;> split <;> omega
/-- Together, the two arcs contain all a-vertices except for the end of the chord. -/
theorem ia_add {a b : Nat} (ha : a < m) (hb : b < n) : K.ia 0 a b + K.ia 1 a b + 1 = m := by
  have h1 := K.c_pa a
  have h2 := K.d_pb b
  have h3 := K.tot (K.pb b)
  have h4 := K.tot (K.pb b + 1)
  have h5 := K.c_per (K.pa a)
  have h7 := K.c_per (K.pb b)
  have h9 := K.pa_ne_pb a b
  have b1 := K.pa_bound ha
  have b2 := K.pb_bound hb
  have h10 : K.c (K.pb b) ≤ m := by
    have := K.c_mono (show K.pb b ≤ 0 + (m + n) by omega); rw [K.c_per, K.zero.1] at this; omega
  unfold ia en st
  simp only [ite_true, Nat.one_ne_zero, ite_false]
  by_cases h : K.pa a < K.pb b
  · have := K.pa_lt.1 h
    rw [ite_eq_left h, ite_eq_right (c := K.pb b < K.pa a) (by omega)]; omega
  · have := mt K.pa_lt.2 h
    rw [ite_eq_right h, ite_eq_left (c := K.pb b < K.pa a) (by omega)]; omega

theorem inside_a {s r a t : Nat} (h : K.pa a + (m + n) * t = r) (h1 : s < r) {e : Nat} (h2 : r < e) : ∃ k, k < K.c e - K.c (s + 1) ∧ (K.c (s + 1) + k) % m = a % m := by
  have key : ∀ t : Nat, K.pa (a + m * t) = K.pa a + (m + n) * t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [Nat.mul_succ, ← Nat.add_assoc, K.pa_per, ih, Nat.mul_succ]; omega
  rw [← key] at h
  have h3 := K.pa_lt.1 (show K.pa (a + m * t) < e by omega)
  have h4 : K.c (s + 1) ≤ a + m * t := Nat.le_of_not_lt fun h5 => by have := K.pa_lt.2 h5; omega
  exact ⟨a + m * t - K.c (s + 1), by omega, by rw [Nat.add_sub_cancel' h4, Nat.add_mul_mod_self_left]⟩
theorem inside_b {s r b t : Nat} (h : K.pb b + (m + n) * t = r) (h1 : s < r) {e : Nat} (h2 : r < e) : ∃ k, k < K.d e - K.d (s + 1) ∧ (K.d (s + 1) + k) % n = b % n := by
  have key : ∀ t : Nat, K.pb (b + n * t) = K.pb b + (m + n) * t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [Nat.mul_succ, ← Nat.add_assoc, K.pb_per, ih, Nat.mul_succ]; omega
  rw [← key] at h
  have h3 := K.pb_lt.1 (show K.pb (b + n * t) < e by omega)
  have h4 : K.d (s + 1) ≤ b + n * t := Nat.le_of_not_lt fun h5 => by have := K.pb_lt.2 h5; omega
  exact ⟨b + n * t - K.d (s + 1), by omega, by rw [Nat.add_sub_cancel' h4, Nat.add_mul_mod_self_left]⟩
/-- If two chords cross, then each arc of the first chord contains an end of the second chord. -/
theorem crossing_inside {a b a' b' : Nat} (ha : a < m) (hb : b < n) (ha' : a' < m) (hb' : b' < n) (hne : a ≠ a') (hne' : b ≠ b') (hJ : K.J a b a' b' ≠ 0) (σ : Nat) :
    (∃ k, k < K.ia σ a b ∧ (K.c (K.st σ a b + 1) + k) % m = a') ∨ ∃ k, k < K.jb σ a b ∧ (K.d (K.st σ a b + 1) + k) % n = b' := by
  have b1 := K.pa_bound ha
  have b2 := K.pb_bound hb
  have b3 := K.pa_bound ha'
  have b4 := K.pb_bound hb'
  have e1 := K.pa_ne_pb a b
  have e2 := K.pa_ne_pb a b'
  have e3 := K.pa_ne_pb a' b
  have e5 : K.pa a ≠ K.pa a' := fun e => hne (by have := K.c_pa a; have := K.c_pa a'; rw [e] at *; omega)
  have e6 : K.pb b ≠ K.pb b' := fun e => hne' (by have := K.d_pb b; have := K.d_pb b'; rw [e] at *; omega)
  have mA := Nat.mod_eq_of_lt ha'
  have mB := Nat.mod_eq_of_lt hb'
  -- one of the two ends of the second chord lies between the ends of the first chord
  have h1 : (min (K.pa a) (K.pb b) < K.pa a' ∧ K.pa a' < max (K.pa a) (K.pb b)) ↔ ¬ (min (K.pa a) (K.pb b) < K.pb b' ∧ K.pb b' < max (K.pa a) (K.pb b)) := by
    unfold J tt at hJ
    constructor
    · intro h2 h3; apply hJ; split <;> split <;> split <;> split <;> omega
    · intro h2
      refine Classical.byContradiction fun h3 => hJ ?_
      split <;> split <;> split <;> split <;> omega
  have A0 : ∀ {s e : Nat}, s < K.pa a' → K.pa a' < e → ∃ k, k < K.c e - K.c (s + 1) ∧ (K.c (s + 1) + k) % m = a' := fun h2 h3 => by
    have := K.inside_a (t := 0) rfl h2 h3; rwa [mA] at this
  have A1 : ∀ {s e : Nat}, s < K.pa a' + (m + n) → K.pa a' + (m + n) < e → ∃ k, k < K.c e - K.c (s + 1) ∧ (K.c (s + 1) + k) % m = a' := fun h2 h3 => by
    have := K.inside_a (a := a') (t := 1) (by rw [Nat.mul_one]) h2 h3; rwa [mA] at this
  have B0 : ∀ {s e : Nat}, s < K.pb b' → K.pb b' < e → ∃ k, k < K.d e - K.d (s + 1) ∧ (K.d (s + 1) + k) % n = b' := fun h2 h3 => by
    have := K.inside_b (t := 0) rfl h2 h3; rwa [mB] at this
  have B1 : ∀ {s e : Nat}, s < K.pb b' + (m + n) → K.pb b' + (m + n) < e → ∃ k, k < K.d e - K.d (s + 1) ∧ (K.d (s + 1) + k) % n = b' := fun h2 h3 => by
    have := K.inside_b (b := b') (t := 1) (by rw [Nat.mul_one]) h2 h3; rwa [mB] at this
  unfold ia jb en st
  by_cases hσ : σ = 0
  · simp only [hσ, ite_true]
    by_cases h : K.pa a < K.pb b
    · rw [ite_eq_left h]
      by_cases h2 : K.pa a < K.pa a' ∧ K.pa a' < K.pb b
      · exact Or.inl (A0 h2.1 h2.2)
      · exact Or.inr (B0 (by omega) (by omega))
    · rw [ite_eq_right h]
      by_cases h2 : K.pa a < K.pa a'
      · exact Or.inl (A0 h2 (by omega))
      · by_cases h3 : K.pa a' < K.pb b
        · exact Or.inl (A1 (by omega) (by omega))
        · by_cases h4 : K.pa a < K.pb b'
          · exact Or.inr (B0 h4 (by omega))
          · exact Or.inr (B1 (by omega) (by omega))
  · simp only [hσ, ite_false]
    by_cases h : K.pb b < K.pa a
    · rw [ite_eq_left h]
      by_cases h2 : K.pb b < K.pa a' ∧ K.pa a' < K.pa a
      · exact Or.inl (A0 h2.1 h2.2)
      · exact Or.inr (B0 (by omega) (by omega))
    · rw [ite_eq_right h]
      by_cases h2 : K.pb b < K.pa a'
      · exact Or.inl (A0 h2 (by omega))
      · by_cases h3 : K.pa a' < K.pa a
        · exact Or.inl (A1 (by omega) (by omega))
        · by_cases h4 : K.pb b < K.pb b'
          · exact Or.inr (B0 h4 (by omega))
          · exact Or.inr (B1 (by omega) (by omega))
end Circ
end BookCrossing.Order
