import BookCrossing.Every.Copies
import BookCrossing.Every.Distances
import BookCrossing.Order.Pages
/-! The vertices on a circle as a sequence of positions: sums over the vertices of one part, crossings and short arcs. -/
namespace BookCrossing.Every
open BookCrossing.Order

section
variable {m n : Nat} (K : Circ m n)
/-- `1` if there is an a-vertex at the position `t`, and `0` if there is a b-vertex -/
def kind (t : Nat) : Nat := K.c (t + 1) - K.c t
theorem kind_cases (t : Nat) : (kind K t = 1 ∧ K.c (t + 1) = K.c t + 1 ∧ K.d (t + 1) = K.d t ∧ K.pa (K.c t) = t) ∨ (kind K t = 0 ∧ K.c (t + 1) = K.c t ∧ K.d (t + 1) = K.d t + 1 ∧ K.pb (K.d t) = t) := by
  have h1 := K.tot t
  have h2 := K.tot (t + 1)
  unfold kind
  rcases K.step t with h | h
  · exact Or.inl ⟨by omega, h.1, by omega, h.2⟩
  · exact Or.inr ⟨by omega, by omega, h.1, h.2⟩
theorem kind_le (t : Nat) : kind K t ≤ 1 := by rcases kind_cases K t with h | h <;> omega
theorem kind_per (t : Nat) : kind K (t + (m + n)) = kind K t := by
  unfold kind
  rw [show t + (m + n) + 1 = t + 1 + (m + n) by omega, K.c_per, K.c_per]; omega
theorem c_zero : K.c 0 = 0 ∧ K.d 0 = 0 := by have := K.tot 0; omega
theorem c_all : K.c (m + n) = m ∧ K.d (m + n) = n := by
  have h1 := K.c_per 0
  have h2 := K.tot (m + n)
  rw [Nat.zero_add, (c_zero K).1] at h1; omega

/-! ## Sums over the vertices -/
theorem sum_a' (H : Nat → Nat) : ∀ t, sumN (K.c t) (fun a => H (K.pa a)) = sumN t fun s => kind K s * H s
  | 0 => by rw [(c_zero K).1]; rfl
  | t + 1 => by
    show _ = (sumN t fun s => kind K s * H s) + kind K t * H t
    rw [← sum_a' H t]
    rcases kind_cases K t with h | h
    · rw [h.2.1, h.1, Nat.one_mul]
      show _ + H (K.pa (K.c t)) = _
      rw [h.2.2.2]
    · rw [h.2.1, h.1, Nat.zero_mul, Nat.add_zero]
theorem sum_b' (H : Nat → Nat) : ∀ t, sumN (K.d t) (fun b => H (K.pb b)) = sumN t fun s => (1 - kind K s) * H s
  | 0 => by rw [(c_zero K).2]; rfl
  | t + 1 => by
    show _ = (sumN t fun s => (1 - kind K s) * H s) + (1 - kind K t) * H t
    rw [← sum_b' H t]
    rcases kind_cases K t with h | h
    · rw [h.2.2.1, h.1, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    · rw [h.2.2.1, h.1, Nat.sub_zero, Nat.one_mul]
      show _ + H (K.pb (K.d t)) = _
      rw [h.2.2.2]
/-- a sum over all a-vertices -/
theorem sum_a (H : Nat → Nat) : sumN m (fun a => H (K.pa a)) = sumN (m + n) fun s => kind K s * H s := by
  rw [← sum_a' K H, (c_all K).1]
/-- a sum over all b-vertices -/
theorem sum_b (H : Nat → Nat) : sumN n (fun b => H (K.pb b)) = sumN (m + n) fun s => (1 - kind K s) * H s := by
  rw [← sum_b' K H, (c_all K).2]

/-! ## Sums over all edges -/
theorem full2 (n : Nat) (F : Nat → Nat → Nat) (h0 : ∀ u, F u u = 0) : (sumN n fun u => sumN n fun v => F u v) = t2 n fun u v => F u v + F v u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : (sumN n fun u => sumN (n + 1) fun v => F u v) = (sumN n fun u => sumN n fun v => F u v) + sumN n fun u => F u n := by
      rw [← sumN_add]; rfl
    show (sumN n fun u => sumN (n + 1) fun v => F u v) + ((sumN n fun v => F n v) + F n n) = _
    have h2 : (sumN n fun u => F u n + F n u) = (sumN n fun u => F u n) + sumN n fun v => F n v := sumN_add n _ _
    rw [t2_succ, h1, ih, h0, h2]; omega
/-- a symmetric function of the two ends of an edge -/
theorem sum_edges (H : Nat → Nat → Nat) (hs : ∀ u v, H u v = H v u) : (sumN m fun a => sumN n fun b => H (K.pa a) (K.pb b)) = t2 (m + n) fun u v => ne01 (kind K) u v * H u v := by
  rw [sumN_congr fun a _ => sum_b K (H (K.pa a)), sum_a K fun x => sumN (m + n) fun s => (1 - kind K s) * H x s,
    sumN_congr (G := fun u => sumN (m + n) fun v => kind K u * ((1 - kind K v) * H u v)) fun u _ => (sumN_mul _ _ _).symm, full2]
  · refine t2_congr fun u v _ _ => ?_
    rw [hs v u]
    unfold ne01
    rcases bit_cases (kind_le K u) with h1 | h1 <;> rcases bit_cases (kind_le K v) with h2 | h2 <;> rw [h1, h2] <;> simp
  · intro u
    rcases bit_cases (kind_le K u) with h1 | h1 <;> rw [h1] <;> simp
end

/-! ## Short arcs -/
theorem prod_sub (p x y : Nat) : p * (p - (x + y)) ≤ (p - x) * (p - y) := by
  rcases Nat.lt_or_ge (x + y) p with h | h
  · obtain ⟨z, rfl⟩ : ∃ z, p = x + y + z := ⟨p - (x + y), by omega⟩
    rw [show x + y + z - (x + y) = z by omega, show x + y + z - x = y + z by omega, show x + y + z - y = x + z by omega]
    have : (y + z) * (x + z) = (x + y + z) * z + x * y := by grind
    omega
  · rw [show p - (x + y) = 0 by omega, Nat.mul_zero]; exact Nat.zero_le _
/-- the weight of an arc of length `e` -/
def wt (p e : Nat) : Nat := p * (p + 1 - e)
section
variable {m n : Nat} (K : Circ m n)
theorem phi_ge {p d σ a b : Nat} (hd : d + 1 = p) (ha : a < m) (hb : b < n) : ((wt p (K.en σ a b - K.st σ a b) : Nat) : Int) ≤ phi K p d σ a b := by
  have h1 := K.st_lt_en (σ := σ) ha hb
  have h2 := K.tot (K.en σ a b)
  have h3 := K.tot (K.st σ a b + 1)
  have h4 := K.c_mono (show K.st σ a b + 1 ≤ K.en σ a b from h1)
  have h5 := K.d_mono (show K.st σ a b + 1 ≤ K.en σ a b from h1)
  have h6 := prod_sub p (K.ia σ a b) (K.jb σ a b)
  unfold phi
  rw [← Int.natCast_mul, hd]
  refine Int.ofNat_le.2 (Nat.le_trans (Nat.le_of_eq ?_) h6)
  unfold wt Circ.ia Circ.jb
  congr 1; omega
/-- the lengths of the two arcs between two positions -/
def two (f : Nat → Nat) (N u v : Nat) : Nat := f (max u v - min u v) + f (N - (max u v - min u v))
theorem two_arcs (f : Nat → Nat) {a b : Nat} (ha : a < m) (hb : b < n) : f (K.en 0 a b - K.st 0 a b) + f (K.en 1 a b - K.st 1 a b) = two f (m + n) (K.pa a) (K.pb b) := by
  have h1 := K.pa_bound ha
  have h2 := K.pb_bound hb
  have h3 := K.pa_ne_pb a b
  unfold Circ.en Circ.st two
  rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (show ¬ (1 = 0) by omega), ite_eq_right (show ¬ (1 = 0) by omega)]
  by_cases h : K.pa a < K.pb b
  · rw [ite_eq_left h, ite_eq_right (by omega)]
    congr 2 <;> omega
  · rw [ite_eq_right h, ite_eq_left (by omega), Nat.add_comm]
    congr 2 <;> omega
/-- The sum over all arcs is at least a sum over the pairs of different vertices that only depends on their distances. -/
theorem Phi_ge {p d : Nat} (hd : d + 1 = p) (hL : 0 < m + n) : ((sumN (m + n) fun e => wt p e * dist (kind K) (m + n) e : Nat) : Int) ≤ Phi K p d := by
  have h1 := pairs_dist (kind K) (m + n) (kind_per K) hL (wt p)
  have h2 := sum_edges K (two (wt p) (m + n)) fun u v => by unfold two; rw [Nat.max_comm, Nat.min_comm]
  have h3 : (t2 (m + n) fun u v => ne01 (kind K) u v * two (wt p) (m + n) u v) = t2 (m + n) fun u v => ne01 (kind K) u v * (wt p (v - u) + wt p (m + n - (v - u))) :=
    t2_congr fun u v h _ => by unfold two; rw [Nat.max_eq_right (Nat.le_of_lt h), Nat.min_eq_left (Nat.le_of_lt h)]
  rw [← h1, ← h3, ← h2, ← S_cast]
  unfold Phi
  rw [show (S 2 fun σ => S m fun a => S n fun b => phi K p d σ a b) = 0 + (S m fun a => S n fun b => phi K p d 0 a b) + S m fun a => S n fun b => phi K p d 1 a b from rfl, Int.zero_add, ← S_add]
  refine S_mono fun a ha => ?_
  rw [← S_cast, ← S_add]
  refine S_mono fun b hb => ?_
  rw [← two_arcs K (wt p) ha hb, Int.natCast_add]
  exact Int.add_le_add (phi_ge K hd ha hb) (phi_ge K hd ha hb)
end
end BookCrossing.Every
