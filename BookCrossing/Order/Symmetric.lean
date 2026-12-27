import BookCrossing.Order.Alternating
/-! # Orders of the vertices with a rotational symmetry -/
namespace BookCrossing.Order
open BookCrossing
variable {m n k p d : Nat}

/-- a sum over shifted arguments -/
theorem S_shift (F : Nat → Int) (w : Int) (h : ∀ a, F (a + m) = F a + w) : ∀ s : Nat, S m (fun a => F (a + s)) = S m F + s * w
  | 0 => by simp
  | s + 1 => by
    have h1 := S_succ' (fun a => F (a + s)) m
    have h2 : S m (fun a => F (a + 1 + s)) = S m fun a => F (a + (s + 1)) := S_ext (fun a => by rw [Nat.add_assoc, Nat.add_comm 1 s]) m
    rw [S_succ, S_shift F w h s, Nat.zero_add, Nat.add_comm m s, h, h2] at h1
    push_cast; grind
/-- the first `g ≤ q` terms of `q, q - 1, …` have at least the average `(q + 1) / 2` -/
theorem first_terms {g q : Nat} (h : g ≤ q) : (g : Int) * (q + 1) ≤ 2 * S q fun j => if j < g then ((q - j : Nat) : Int) else 0 := by
  obtain ⟨e, rfl⟩ : ∃ e, q = g + e := ⟨q - g, by omega⟩
  have h1 : 2 * S g (fun j => ((g + e : Nat) : Int) - j) = g * (g + 2 * e + 1) := by
    have h2 := S_down g
    rw [S_ext (G := fun j => ((g : Int) - j) + e) (fun j => by push_cast; omega), S_add, S_const, Int.mul_add, h2]; grind
  rw [S_append, S_congr (n := g) (G := fun j => ((g + e : Nat) : Int) - j) (fun j hj => by rw [ite_eq_left hj]; omega), S_eq_zero (n := e) fun j _ => ite_eq_right (by omega), Int.add_zero, h1]
  have h3 : (0 : Int) ≤ g * e := Int.mul_nonneg (by omega) (by omega)
  push_cast; grind

/-- the number of b-vertices before the a-vertex `a` -/
def Circ.da (K : Circ m n) (a : Nat) : Nat := K.d (K.pa a)
theorem Circ.da_per (K : Circ m n) (a : Nat) : K.da (a + m) = K.da a + n := by unfold da; rw [K.pa_per, K.d_per]
theorem Circ.da_mono (K : Circ m n) {a a' : Nat} (h : a ≤ a') : K.da a ≤ K.da a' := by
  rcases Nat.eq_or_lt_of_le h with e | h1
  · subst e; exact Nat.le_refl _
  · exact K.d_mono (Nat.le_of_lt (K.pa_mono.2 h1))

/-- the terms of the arcs from an a-vertex to the following b-vertices -/
theorem phi_first (K : Circ m n) {a b : Nat} (ha : a < m) (hb : b < n) :
    phi K p d 0 a b = (fun j => ((p - (K.c (K.pb (K.da a + j)) - (a + 1)) : Nat) : Int) * ((d + 1 - j : Nat) : Int)) (if K.da a ≤ b then b - K.da a else b + n - K.da a) := by
  have h1 := K.c_pa a
  have h2 := K.tot (K.pa a)
  have h3 := K.tot (K.pa a + 1)
  have h4 := K.d_pb b
  have h5 := K.pa_ne_pb a b
  have h6 : K.pb b < K.pa a ↔ b < K.da a := K.pb_lt
  have h7 : K.da a ≤ n := Circ.d_le (Nat.le_of_lt (K.pa_bound ha))
  have h8 : K.d (K.pa a + 1) = K.da a := by show _ = K.d (K.pa a); omega
  unfold phi Circ.ia Circ.jb Circ.en Circ.st
  simp only [ite_true]
  by_cases h : K.da a ≤ b
  · rw [ite_eq_left (c := K.pa a < K.pb b) (by omega), ite_eq_left h, Nat.add_sub_cancel' h, h1.2, h8, h4.1]
  · rw [ite_eq_right (c := K.pa a < K.pb b) (by omega), ite_eq_right h, Nat.add_sub_cancel' (by omega), h1.2, h8, K.pb_per, K.d_per, h4.1]

/-- If every arc from an a-vertex to the `p`-th next a-vertex contains at most `q = d + 1` b-vertices, then the terms of the first arcs have a large sum. -/
theorem half_Phi (K : Circ m n) (hd : d + 1 ≤ n) (h : ∀ a, a < m → K.da (a + p) ≤ K.da a + (d + 1)) :
    n * (p * (p + 1)) * (d + 2) ≤ 4 * S m fun a => S n fun b => phi K p d 0 a b := by
  -- the number of b-vertices in the arcs
  have h1 : S m (fun a => S p fun i => ((K.da (a + (i + 1)) : Nat) : Int) - K.da a) = n * S p fun i => (i : Int) + 1 := by
    rw [S_comm, ← S_mul]
    refine S_ext (fun i => ?_) p
    rw [S_sub, S_shift (fun a => ((K.da a : Nat) : Int)) n (fun a => by rw [K.da_per]; push_cast; rfl) (i + 1)]
    push_cast; grind
  have h2 : ∀ a, a < m → S p (fun i => ((K.da (a + (i + 1)) : Nat) : Int) - K.da a) * (d + 2) ≤ 2 * S n fun b => phi K p d 0 a b := fun a ha => by
    have h3 : K.da a ≤ n := Circ.d_le (Nat.le_of_lt (K.pa_bound ha))
    rw [S_congr fun b hb => phi_first K ha hb, S_rot h3 fun j => ((p - (K.c (K.pb (K.da a + j)) - (a + 1)) : Nat) : Int) * ((d + 1 - j : Nat) : Int)]
    refine Int.le_trans ?_ (Int.mul_le_mul_of_nonneg_left (S_part (l := 0) (p := d + 1) (by omega) fun j _ => Int.mul_nonneg (by omega) (by omega)) (by decide))
    -- the number of a-vertices behind the b-vertex
    have h4 : ∀ j, ((p - (K.c (K.pb (K.da a + (0 + j))) - (a + 1)) : Nat) : Int) = S p fun i => if j < K.da (a + (i + 1)) - K.da a then 1 else 0 := fun j => by
      rw [Nat.zero_add]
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
    rw [S_ext (G := fun j => S p fun i => if j < K.da (a + (i + 1)) - K.da a then ((d + 1 - j : Nat) : Int) else 0) (fun j => by
      rw [← S_mul_right]; refine S_ext (fun i => ?_) p; rw [Nat.zero_add]; split <;> simp) (d + 1), S_comm, ← S_mul, ← S_mul_right]
    refine S_mono fun i hi => ?_
    have h5 := K.da_mono (show a ≤ a + (i + 1) by omega)
    have h6 := K.da_mono (show a + (i + 1) ≤ a + p by omega)
    have h7 := h a ha
    have h8 := first_terms (g := K.da (a + (i + 1)) - K.da a) (q := d + 1) (by omega)
    rw [show ((K.da (a + (i + 1)) : Nat) : Int) - K.da a = ((K.da (a + (i + 1)) - K.da a : Nat) : Int) by omega]
    push_cast at h8; exact h8
  have h3 := S_mono h2
  rw [S_mul_right, h1, S_mul] at h3
  have h4 := S_up p
  generalize S p (fun i => (i : Int) + 1) = u at *
  generalize S m (fun a => S n fun b => phi K p d 0 a b) = Φ at *
  rw [← h4]
  have h5 : (n : Int) * (2 * u) * (d + 2) = 2 * (n * u * (d + 2)) := by grind
  rw [h5]; omega

/-! ### The two parts change their places -/
def Circ.swap (K : Circ m n) : Circ n m where
  c := K.d
  d := K.c
  pa := K.pb
  pb := K.pa
  tot t := by rw [Nat.add_comm]; exact K.tot t
  step t := (K.step t).symm
  c_pa := K.d_pb
  d_pb := K.c_pa
  c_per t := by rw [Nat.add_comm n m]; exact K.d_per t
theorem phi_swap (K : Circ m n) (p d a b : Nat) : phi K (p + 1) d 1 a b = phi K.swap (d + 1) p 0 b a := by
  unfold phi Circ.ia Circ.jb Circ.en Circ.st
  simp only [ite_true, Nat.one_ne_zero, ite_false]
  rw [Int.mul_comm, Nat.add_comm m n]; rfl

/-- The bound for `Φ` if every arc from an a-vertex to the `p`-th next a-vertex contains exactly `q = d + 1` b-vertices. -/
theorem symmetric_Phi (K : Circ (k * (p + 1)) (k * (d + 1))) (hk : 0 < k) (h : ∀ a, a < k * (p + 1) → K.da (a + (p + 1)) = K.da a + (d + 1)) :
    k * (((p + 1) * (p + 2)) * ((d + 1) * (d + 2))) ≤ 2 * Phi K (p + 1) d := by
  have l1 : p + 1 ≤ k * (p + 1) := Nat.le_mul_of_pos_left _ hk
  have l2 : d + 1 ≤ k * (d + 1) := Nat.le_mul_of_pos_left _ hk
  have h1 := half_Phi K (p := p + 1) l2 fun a ha => Nat.le_of_eq (h a ha)
  have h2 := half_Phi K.swap (p := d + 1) (d := p) l1 fun b hb => by
    show K.c (K.pb (b + (d + 1))) ≤ K.c (K.pb b) + (p + 1)
    refine Nat.le_of_not_lt fun h3 => ?_
    -- the first a-vertex behind `b`
    obtain ⟨a, ha⟩ : ∃ a, a = K.c (K.pb b) := ⟨_, rfl⟩
    rw [← ha] at h3
    have h4 := K.pa_lt.2 h3
    have h5 : a ≤ k * (p + 1) := by rw [ha]; exact Circ.c_le (Nat.le_of_lt (K.pb_bound hb))
    have h6 : K.da (a + (p + 1)) = K.da a + (d + 1) := by
      by_cases h7 : a < k * (p + 1)
      · exact h a h7
      · have h8 := h 0 (by omega)
        have h9 := K.da_per 0
        have h10 := K.da_per (0 + (p + 1))
        rw [show a = 0 + k * (p + 1) by omega, h9, show 0 + k * (p + 1) + (p + 1) = 0 + (p + 1) + k * (p + 1) by omega, h10]; omega
    have h7 : ¬ b + (d + 1) < K.da (a + (p + 1)) := fun h8 => by have := K.pb_lt.2 h8; omega
    have h8 : K.pa a < K.pb b := by
      have h9 : ¬ K.pb b < K.pa a := fun h10 => by have : b < K.da a := K.pb_lt.1 h10; omega
      have := K.pa_ne_pb a b; omega
    have h9 := K.pa_lt.1 h8
    omega
  have e5 : Phi K (p + 1) d = (S (k * (p + 1)) fun a => S (k * (d + 1)) fun b => phi K (p + 1) d 0 a b) + S (k * (d + 1)) fun b => S (k * (p + 1)) fun a => phi K.swap (d + 1) p 0 b a := by
    rw [S_comm (fun b a => phi K.swap (d + 1) p 0 b a), S_ext (F := fun a => S (k * (d + 1)) fun b => phi K.swap (d + 1) p 0 b a) (G := fun a => S (k * (d + 1)) fun b => phi K (p + 1) d 1 a b) fun a => S_ext (fun b => (phi_swap K p d a b).symm) _]
    show (0 : Int) + _ + _ = _; rw [Int.zero_add]
  rw [e5]
  generalize S (k * (p + 1)) (fun a => S (k * (d + 1)) fun b => phi K (p + 1) d 0 a b) = Φ₀ at *
  generalize S (k * (d + 1)) (fun b => S (k * (p + 1)) fun a => phi K.swap (d + 1) p 0 b a) = Φ₁ at *
  push_cast at h1 h2 ⊢
  grind

/-! ### Drawings -/
theorem S_split {l r : Nat} (hl : l ≤ r) (hr : r ≤ n) : S n (fun w => if w < l ∨ r ≤ w then 1 else 0) = ((l + n - r : Nat) : Int) := by
  have h1 := S_count l r n
  have h2 : S n (fun w => if w < l ∨ r ≤ w then 1 else 0) + S n (fun w => if l ≤ w ∧ w < r then 1 else 0) = n := by
    rw [← S_add, S_ext (G := fun _ => 1) fun w => by split <;> split <;> omega, S_const, Int.mul_one]
  omega
theorem periodic_da {D : BookDrawing m n k} (h : Periodic D) {K : Circ m n} {x y : Nat → Nat} (hS : Sorted D K x y) (hpm : m / k < m) {a : Nat} (ha : a < m) : K.da (a + m / k) = K.da a + n / k := by
  obtain ⟨p, hp⟩ : ∃ p, p = m / k := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a', a' = if a + p < m then a + p else a + p - m := ⟨_, rfl⟩
  have hb : a' < m := by rw [ha']; split <;> omega
  have h1 := h ⟨x a, hS.ha a ha⟩ ⟨x a', hS.ha a' hb⟩
  have d1 : K.da a ≤ n := Circ.d_le (Nat.le_of_lt (K.pa_bound ha))
  have d2 : K.da a' ≤ n := Circ.d_le (Nat.le_of_lt (K.pa_bound hb))
  have cA : ((sumFin m fun l => if Before (D.a ⟨x a, hS.ha a ha⟩) (D.a l) (D.a ⟨x a', hS.ha a' hb⟩) then 1 else 0 : Nat) : Int) = S m fun l => if Before (K.pa a) (K.pa l) (K.pa a') then 1 else 0 := by
    rw [sumFin_S _ (fun l => if Before (posA D (x a)) (posA D l) (posA D (x a')) then 1 else 0) fun l => by rw [posA_eq D (hS.ha a ha), posA_eq D l.isLt, posA_eq D (hS.ha a' hb)]; split <;> rfl, ← hS.sa]
    refine S_congr fun l hl => ?_
    have := hS.aa a l ha hl; have := hS.aa l a hl ha; have := hS.aa l a' hl hb; have := hS.aa a' a hb ha
    have e : Before (posA D (x a)) (posA D (x l)) (posA D (x a')) ↔ Before (K.pa a) (K.pa l) (K.pa a') := by unfold Before; omega
    by_cases h2 : Before (K.pa a) (K.pa l) (K.pa a')
    · rw [ite_eq_left h2, ite_eq_left (e.2 h2)]
    · rw [ite_eq_right h2, ite_eq_right (mt e.1 h2)]
  have cB : ((sumFin n fun p => if Before (D.a ⟨x a, hS.ha a ha⟩) (D.b p) (D.a ⟨x a', hS.ha a' hb⟩) then 1 else 0 : Nat) : Int) = S n fun b => if Before (K.pa a) (K.pb b) (K.pa a') then 1 else 0 := by
    rw [sumFin_S _ (fun l => if Before (posA D (x a)) (posB D l) (posA D (x a')) then 1 else 0) fun l => by rw [posA_eq D (hS.ha a ha), posB_eq D l.isLt, posA_eq D (hS.ha a' hb)]; split <;> rfl, ← hS.sb]
    refine S_congr fun l hl => ?_
    have := hS.ab a l ha hl; have := hS.ab a' l hb hl; have := hS.aa a' a hb ha
    have := K.pa_ne_pb a l; have := K.pa_ne_pb a' l; have := posA_ne D (hS.ha a ha) (hS.hb l hl); have := posA_ne D (hS.ha a' hb) (hS.hb l hl)
    have e : Before (posA D (x a)) (posB D (y l)) (posA D (x a')) ↔ Before (K.pa a) (K.pb l) (K.pa a') := by unfold Before; omega
    by_cases h2 : Before (K.pa a) (K.pb l) (K.pa a')
    · rw [ite_eq_left h2, ite_eq_left (e.2 h2)]
    · rw [ite_eq_right h2, ite_eq_right (mt e.1 h2)]
  have m1 : K.pa a' < K.pa a ↔ a' < a := K.pa_mono
  rw [← hp] at h1 ⊢
  by_cases h3 : a + p < m
  · rw [ite_eq_left h3] at ha'
    rw [S_ext (G := fun l => if a ≤ l ∧ l < a' then 1 else 0) (fun l => by
      have := K.pa_mono (a := l) (a' := a); have := K.pa_mono (a := l) (a' := a')
      unfold Before; split <;> split <;> omega) m, S_count] at cA
    rw [S_ext (G := fun b => if K.da a ≤ b ∧ b < K.da a' then 1 else 0) (fun b => by
      have : K.pb b < K.pa a ↔ b < K.da a := K.pb_lt
      have : K.pb b < K.pa a' ↔ b < K.da a' := K.pb_lt
      unfold Before; split <;> split <;> omega) n, S_count] at cB
    have h4 := K.da_mono (show a ≤ a' by omega)
    have h5 := h1 (by omega)
    rw [← ha']; omega
  · rw [ite_eq_right h3] at ha'
    have h4 := K.da_mono (show a' ≤ a by omega)
    rw [S_ext (G := fun l => if l < a' ∨ a ≤ l then 1 else 0) (fun l => by
      have := K.pa_mono (a := l) (a' := a); have := K.pa_mono (a := l) (a' := a')
      unfold Before; split <;> split <;> omega) m, S_split (by omega) (by omega)] at cA
    rw [S_ext (G := fun b => if b < K.da a' ∨ K.da a ≤ b then 1 else 0) (fun b => by
      have : K.pb b < K.pa a ↔ b < K.da a := K.pb_lt
      have : K.pb b < K.pa a' ↔ b < K.da a' := K.pb_lt
      unfold Before; split <;> split <;> omega) n, S_split h4 d1] at cB
    have h5 := h1 (by omega)
    have h6 := K.da_per a'
    rw [show a + p = a' + m by omega, h6]; omega

/-- **The lower bound for orders with a rotational symmetry.** -/
theorem periodic_bound (hk : 2 ≤ k) (hm : k ∣ m) (hn : k ∣ n) (D : BookDrawing m n k) (h : Periodic D) : m / k * (m - k) * (n / k * (n - k)) ≤ 4 * crossings D := by
  obtain ⟨p, rfl⟩ := hm
  obtain ⟨q, rfl⟩ := hn
  rw [Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
  rcases Nat.eq_zero_or_pos p with h1 | h1
  · subst h1; simp
  rcases Nat.eq_zero_or_pos q with h2 | h2
  · subst h2; simp
  obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
  have h3 : 2 * (p + 1) ≤ k * (p + 1) := Nat.mul_le_mul_right (p + 1) hk
  have h4 : 2 * (d + 1) ≤ k * (d + 1) := Nat.mul_le_mul_right (d + 1) hk
  obtain ⟨K, x, y, hS⟩ := exists_sorted D (by omega) (by omega)
  have h5 := symmetric_Phi K (by omega) fun a ha => by
    have h6 := periodic_da h hS (by rw [Nat.mul_div_cancel_left _ (by omega)]; omega) ha
    rwa [Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)] at h6
  have h6 := bound_of_Phi hk D hS (p := p + 1) (d := d) (by omega) (by omega) (by push_cast; rw [show (p : Int) + 1 + 1 = p + 2 by omega]; exact h5)
  refine Int.ofNat_le.1 ?_
  rw [show k * (p + 1) - k = k * p by rw [Nat.mul_succ]; omega, show k * (d + 1) - k = k * d by rw [Nat.mul_succ]; omega]
  push_cast at h6 ⊢
  refine Int.le_trans (Int.le_of_eq ?_) h6
  grind
end BookCrossing.Order
