import BookCrossing.Order.Alternations
/-! # Orders of the vertices with a rotational symmetry: the lower bound with the number of alternating sets -/
namespace BookCrossing.Order
open BookCrossing
variable {m n k p q d : Nat}

theorem S_mul_add (p : Nat) (F : Nat → Int) : ∀ k, S (k * p) F = S k fun s => S p fun r => F (p * s + r)
  | 0 => by rw [Nat.zero_mul]; rfl
  | k + 1 => by rw [Nat.succ_mul, S_append, S_mul_add p F k, S_succ, Nat.mul_comm k p]
/-- The order does not change under a rotation by `p + q` positions, and `p` of these positions belong to a-vertices. -/
def Rot (K : Circ m n) (p q : Nat) : Prop := ∀ t, K.c (t + (p + q)) = K.c t + p
theorem Rot.d_add {K : Circ m n} (h : Rot K p q) (t : Nat) : K.d (t + (p + q)) = K.d t + q := by
  have := K.tot t; have := K.tot (t + (p + q)); have := h t; omega
theorem Rot.swap {K : Circ m n} (h : Rot K p q) : Rot K.swap q p := fun t => by rw [Nat.add_comm q p]; exact h.d_add t
theorem Rot.pa {K : Circ m n} (h : Rot K p q) (a : Nat) : K.pa (a + p) = K.pa a + (p + q) := by
  have h1 := K.c_pa a
  have h2 := h (K.pa a)
  have h3 := h (K.pa a + 1)
  rw [show K.pa a + 1 + (p + q) = K.pa a + (p + q) + 1 by omega] at h3
  rcases K.step (K.pa a + (p + q)) with h4 | h4
  · rw [h2, h1.1] at h4; exact h4.2
  · have := K.tot (K.pa a + (p + q)); have := K.tot (K.pa a + (p + q) + 1); omega
theorem Rot.da {K : Circ m n} (h : Rot K p q) (a : Nat) : K.da (a + p) = K.da a + q := by unfold Circ.da; rw [h.pa, h.d_add]
theorem Rot.da_mul {K : Circ m n} (h : Rot K p q) (a : Nat) : ∀ s, K.da (a + p * s) = K.da a + q * s
  | 0 => rfl
  | s + 1 => by rw [Nat.mul_succ, ← Nat.add_assoc, h.da, h.da_mul a s, Nat.mul_succ]; omega
theorem Rot.of_da (K : Circ m n) (hm : 0 < m) (h : ∀ a, a < m → K.da (a + p) = K.da a + q) : Rot K p q := by
  have h1 : ∀ a, K.da (a + p) = K.da a + q := fun a => by
    induction a using Nat.strongRecOn with
    | ind a ih =>
      by_cases h2 : a < m
      · exact h a h2
      · have h3 := ih (a - m) (by omega)
        have h4 := K.da_per (a - m)
        have h5 := K.da_per (a - m + p)
        rw [show a - m + m = a by omega] at h4
        rw [show a - m + p + m = a + p by omega] at h5
        omega
  have h2 : ∀ a, K.pa a = a + K.da a := fun a => by have h3 := K.tot (K.pa a); have h4 := K.c_pa a; unfold Circ.da; omega
  intro t
  have e1 := K.c_per t
  have e2 := K.c_per (t + (p + q))
  have h3 := K.pa_lt.2 (show K.c (t + (m + n)) - 1 < K.c (t + (m + n)) by omega)
  have h4 := mt K.pa_lt.1 (show ¬ K.c (t + (m + n)) < K.c (t + (m + n)) by omega)
  have h5 : K.c (t + (m + n)) - 1 + p < K.c (t + (p + q) + (m + n)) := K.pa_lt.1 (by
    have := h1 (K.c (t + (m + n)) - 1); have := h2 (K.c (t + (m + n)) - 1); have := h2 (K.c (t + (m + n)) - 1 + p); omega)
  have h6 : ¬ K.c (t + (m + n)) + p < K.c (t + (p + q) + (m + n)) := mt K.pa_lt.2 (by
    have := h1 (K.c (t + (m + n))); have := h2 (K.c (t + (m + n))); have := h2 (K.c (t + (m + n)) + p); omega)
  omega

/-! ### The number of alternating sets -/
/-- the sum over all arcs from an a-vertex to one of the `p` next a-vertices -/
def arcs (K : Circ m n) (p q : Nat) : Int := S m fun a => S p fun r => (((K.da (a + r) : Nat) : Int) - K.da a) * (q - (((K.da (a + r) : Nat) : Int) - K.da a))
theorem S_quad (q g c : Int) : ∀ k : Nat, 6 * S k (fun s => (g + q * s) * (c - (g + q * s))) = 3 * (k * (k - 1)) * (q * c) + 6 * k * (g * c) - q * q * (k * (k - 1) * (2 * k - 1)) - 6 * (q * g) * (k * (k - 1)) - 6 * k * (g * g)
  | 0 => by simp [S]
  | k + 1 => by rw [S_succ, Int.mul_add, S_quad q g c k]; push_cast; grind
theorem alt_rot {K : Circ (k * p) (k * q)} (h : Rot K p q) : 3 * alt K = k * k * (k * k - 1) * (p * p * (q * q)) + 6 * k * arcs K p q := by
  have h1 : ∀ a, 6 * S (k * p) (fun i => (((K.da (a + i) : Nat) : Int) - K.da a) * ((k * q : Nat) - (((K.da (a + i) : Nat) : Int) - K.da a)))
      = p * (k * (k * k - 1) * (q * q)) + 6 * k * S p fun r => (((K.da (a + r) : Nat) : Int) - K.da a) * (q - (((K.da (a + r) : Nat) : Int) - K.da a)) := fun a => by
    rw [S_mul_add, S_comm, ← S_mul, ← S_mul, ← S_const, ← S_add]
    apply S_ext; intro r
    have h2 := S_quad q (((K.da (a + r) : Nat) : Int) - K.da a) (k * q) k
    rw [S_ext (G := fun s : Nat => (((K.da (a + r) : Nat) : Int) - K.da a + q * s) * (k * q - (((K.da (a + r) : Nat) : Int) - K.da a + q * s))) fun s => by
      rw [show a + (p * s + r) = a + r + p * s by omega, h.da_mul]; push_cast; grind, h2]
    grind
  rw [alt_eq, show ∀ z : Int, 3 * (2 * z) = 6 * z by omega, ← S_mul, S_ext h1, S_add, S_const, S_mul]
  unfold arcs; push_cast; grind
theorem alternations_rot {D : BookDrawing (k * p) (k * q) k} {K : Circ (k * p) (k * q)} {x y : Nat → Nat} (hS : Sorted D K x y) (h : Rot K p q) :
    12 * (alternations D : Int) = (k * k - 1) * ((p * (k * q)) * (p * (k * q))) + 6 * k * arcs K p q := by
  have h1 := alt_rot h
  rw [← alternations_alt hS] at h1
  grind
theorem Rot.arc_le {K : Circ m n} (h : Rot K p q) (a : Nat) {i : Nat} (hi : i ≤ p) : K.da a ≤ K.da (a + i) ∧ K.da (a + i) ≤ K.da a + q :=
  ⟨K.da_mono (by omega), by rw [← h.da]; exact K.da_mono (by omega)⟩
theorem arcs_nonneg {K : Circ m n} (h : Rot K p q) : 0 ≤ arcs K p q :=
  S_nonneg fun a _ => S_nonneg fun r hr => by have := h.arc_le a (Nat.le_of_lt hr); exact Int.mul_nonneg (by omega) (by omega)

/-! ### The sum over all arcs -/
theorem S_short {F : Nat → Int} {l n : Nat} (h : l ≤ n) (h0 : ∀ i, l ≤ i → F i = 0) : S n F = S l F := by
  obtain ⟨e, rfl⟩ : ∃ e, n = l + e := ⟨n - l, by omega⟩
  rw [S_append, S_eq_zero (n := e) fun i _ => h0 _ (by omega), Int.add_zero]
theorem first_terms_eq {g q : Nat} (h : g ≤ q) : 2 * S q (fun j => if j < g then ((q - j : Nat) : Int) else 0) = g * (2 * q + 1 - g) := by
  obtain ⟨e, rfl⟩ : ∃ e, q = g + e := ⟨q - g, by omega⟩
  have h1 : 2 * S g (fun j => ((g + e : Nat) : Int) - j) = g * (g + 2 * e + 1) := by
    have h2 := S_down g
    rw [S_ext (G := fun j => ((g : Int) - j) + e) (fun j => by push_cast; omega), S_add, S_const, Int.mul_add, h2]; grind
  rw [S_append, S_congr (n := g) (G := fun j => ((g + e : Nat) : Int) - j) (fun j hj => by rw [ite_eq_left hj]; omega), S_eq_zero (n := e) fun j _ => ite_eq_right (by omega), Int.add_zero, h1]
  push_cast; grind
theorem half_Phi_eq {K : Circ m n} (h : Rot K p (d + 1)) (hd : d + 1 ≤ n) : 4 * S m (fun a => S n fun b => phi K p d 0 a b) = n * (p * (p + 1)) * (d + 2) + 2 * arcs K p (d + 1) := by
  -- the number of b-vertices in the arcs
  have h1 : S m (fun a => S p fun i => ((K.da (a + (i + 1)) : Nat) : Int) - K.da a) = n * S p fun i => (i : Int) + 1 := by
    rw [S_comm, ← S_mul]
    refine S_ext (fun i => ?_) p
    rw [S_sub, S_shift (fun a => ((K.da a : Nat) : Int)) n (fun a => by rw [K.da_per]; push_cast; rfl) (i + 1)]
    push_cast; grind
  have h2 : ∀ a, a < m → 2 * S n (fun b => phi K p d 0 a b) = S p (fun i => ((K.da (a + (i + 1)) : Nat) : Int) - K.da a) * (d + 2) + S p fun r => (((K.da (a + r) : Nat) : Int) - K.da a) * ((d + 1 : Nat) - (((K.da (a + r) : Nat) : Int) - K.da a)) := fun a ha => by
    have h3 : K.da a ≤ n := Circ.d_le (Nat.le_of_lt (K.pa_bound ha))
    rw [S_congr fun b _ => phi_first K ha, S_rot h3 fun j => ((p - (K.c (K.pb (K.da a + j)) - (a + 1)) : Nat) : Int) * ((d + 1 - j : Nat) : Int),
      S_short hd fun j hj => by rw [show d + 1 - j = 0 by omega]; simp]
    -- the number of a-vertices behind the b-vertex
    have h4 : ∀ j, ((p - (K.c (K.pb (K.da a + j)) - (a + 1)) : Nat) : Int) = S p fun i => if j < K.da (a + (i + 1)) - K.da a then 1 else 0 := fun j => by
      have h5 := S_count (K.c (K.pb (K.da a + j)) - (a + 1)) p p
      rw [Nat.min_self] at h5
      rw [← h5]
      refine S_congr fun i hi => ?_
      have h6 : K.pb (K.da a + j) < K.pa (a + (i + 1)) ↔ K.da a + j < K.da (a + (i + 1)) := K.pb_lt
      have h7 : K.pa (a + (i + 1)) < K.pb (K.da a + j) ↔ a + (i + 1) < K.c (K.pb (K.da a + j)) := K.pa_lt
      have h8 := K.pa_ne_pb (a + (i + 1)) (K.da a + j)
      by_cases h9 : j < K.da (a + (i + 1)) - K.da a
      · rw [ite_eq_left h9, ite_eq_left (by omega)]
      · rw [ite_eq_right h9, ite_eq_right (by omega)]
    simp only [h4]
    -- the arc to the vertex `a + p` contains `d + 1` b-vertices
    have h5 : S p (fun r => (((K.da (a + r) : Nat) : Int) - K.da a) * ((d + 1 : Nat) - (((K.da (a + r) : Nat) : Int) - K.da a))) = S p fun i => (((K.da (a + (i + 1)) : Nat) : Int) - K.da a) * ((d + 1 : Nat) - (((K.da (a + (i + 1)) : Nat) : Int) - K.da a)) := by
      have h6 := S_succ p fun r => (((K.da (a + r) : Nat) : Int) - K.da a) * ((d + 1 : Nat) - (((K.da (a + r) : Nat) : Int) - K.da a))
      rw [S_succ'] at h6
      have h7 := h.da a
      rw [h7, show ((K.da a + (d + 1) : Nat) : Int) - K.da a = (d + 1 : Nat) by omega, Int.sub_self, Int.mul_zero, Nat.add_zero, Int.sub_self, Int.zero_mul] at h6
      omega
    rw [h5, S_ext (G := fun j => S p fun i => if j < K.da (a + (i + 1)) - K.da a then ((d + 1 - j : Nat) : Int) else 0) (fun j => by
      rw [← S_mul_right]; refine S_ext (fun i => ?_) p; split <;> simp) (d + 1), S_comm, ← S_mul, ← S_mul_right, ← S_add]
    refine S_congr fun i hi => ?_
    have h6 := h.arc_le a (show i + 1 ≤ p from hi)
    rw [first_terms_eq (g := K.da (a + (i + 1)) - K.da a) (q := d + 1) (by omega), show ((K.da (a + (i + 1)) - K.da a : Nat) : Int) = ((K.da (a + (i + 1)) : Nat) : Int) - K.da a by omega]
    push_cast; grind
  have h3 := S_congr h2
  rw [S_mul, S_add, S_mul_right, h1] at h3
  have h4 := S_up p
  unfold arcs
  generalize S p (fun i => (i : Int) + 1) = u at *
  rw [← h4]
  have h5 : (n : Int) * (2 * u) * (d + 2) = 2 * (n * u * (d + 2)) := by grind
  rw [h5]; omega
/-- The sum over the arcs from the b-vertices is the same. -/
theorem arcs_swap {K : Circ (k * p) (k * q)} (hk : 0 < k) (h : Rot K p q) : arcs K.swap q p = arcs K p q := by
  have h1 := alt_rot h
  have h2 := alt_rot (K := K.swap) h.swap
  rw [alt_swap, h1] at h2
  have h3 : (6 * k : Int) * arcs K p q = 6 * k * arcs K.swap q p := by grind
  exact (Int.eq_of_mul_eq_mul_left (by omega) h3).symm
theorem rot_Phi {K : Circ (k * p) (k * (d + 1))} (hk : 0 < k) (hp : 0 < p) (h : Rot K p (d + 1)) : 2 * Phi K p d = k * (p * (p + 1) * ((d + 1) * (d + 2))) + 2 * arcs K p (d + 1) := by
  obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  have h1 := half_Phi_eq h (Nat.le_mul_of_pos_left _ hk)
  have h2 := half_Phi_eq (K := K.swap) h.swap (Nat.le_mul_of_pos_left _ hk)
  rw [arcs_swap hk h] at h2
  have e5 : Phi K (p + 1) d = (S (k * (p + 1)) fun a => S (k * (d + 1)) fun b => phi K (p + 1) d 0 a b) + S (k * (d + 1)) fun b => S (k * (p + 1)) fun a => phi K.swap (d + 1) p 0 b a := by
    rw [S_comm (fun b a => phi K.swap (d + 1) p 0 b a), S_ext (F := fun a => S (k * (d + 1)) fun b => phi K.swap (d + 1) p 0 b a) (G := fun a => S (k * (d + 1)) fun b => phi K (p + 1) d 1 a b) fun a => S_ext (fun b => (phi_swap K p d a b).symm) _]
    show (0 : Int) + _ + _ = _; rw [Int.zero_add]
  rw [e5]
  generalize S (k * (p + 1)) (fun a => S (k * (d + 1)) fun b => phi K (p + 1) d 0 a b) = Φ₀ at *
  generalize S (k * (d + 1)) (fun b => S (k * (p + 1)) fun a => phi K.swap (d + 1) p 0 b a) = Φ₁ at *
  push_cast at h1 h2 ⊢
  grind
theorem periodic_rot (hk : 2 ≤ k) (hp : 0 < p) {D : BookDrawing (k * p) (k * q) k} (h : Periodic D) {K : Circ (k * p) (k * q)} {x y : Nat → Nat} (hS : Sorted D K x y) : Rot K p q := by
  have h1 : 2 * p ≤ k * p := Nat.mul_le_mul_right p hk
  refine Rot.of_da K (by omega) fun a ha => ?_
  have h2 := periodic_da h hS (by rw [Nat.mul_div_cancel_left _ (by omega)]; omega) ha
  rwa [Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)] at h2
/-- the lower bound -/
theorem rot_bound (hk : 2 ≤ k) (hp : 0 < p) (hq : 0 < q) (D : BookDrawing (k * p) (k * q) k) {K : Circ (k * p) (k * q)} {x y : Nat → Nat} (hS : Sorted D K x y) (h : Rot K p q) :
    p * (k * (p - 1)) * (q * (k * (q - 1))) + 2 * (k - 2) * arcs K p q ≤ 4 * (crossings D : Int) := by
  obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
  have h3 : 2 * p ≤ k * p := Nat.mul_le_mul_right p hk
  have h4 : 2 * (d + 1) ≤ k * (d + 1) := Nat.mul_le_mul_right (d + 1) hk
  have h5 := drawing_bound D (p := p) (d := d) (by omega) (by omega) hS
  have h6 := rot_Phi (by omega) hp h
  generalize arcs K p (d + 1) = A at *
  generalize Phi K p d = Φ at *
  obtain ⟨e, rfl⟩ : ∃ e, k = e + 2 := ⟨k - 2, by omega⟩
  have h7 : (e : Int) * (2 * Φ) = e * ((e + 2 : Nat) * (p * (p + 1) * ((d + 1) * (d + 2))) + 2 * A) := by rw [h6]
  push_cast at h5 h7 ⊢
  grind
end BookCrossing.Order
