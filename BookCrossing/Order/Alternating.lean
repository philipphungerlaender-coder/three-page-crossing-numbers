import BookCrossing.Order.Blocks
/-! # Drawings in which the vertices of the two parts alternate: the lower bound -/
namespace BookCrossing.Order
open BookCrossing
variable {n k s : Nat}

theorem Sorted.surjA {m n k : Nat} {D : BookDrawing m n k} {K : Circ m n} {x y : Nat → Nat} (h : Sorted D K x y) {i : Nat} (hi : i < m) : ∃ a, a < m ∧ x a = i := by
  refine Classical.byContradiction fun h2 => ?_
  have h3 := h.sa fun j => if j = i then 1 else 0
  rw [S_eq_zero fun a ha => ite_eq_right fun h4 => h2 ⟨a, ha, h4⟩, S_single (fun _ => 1) hi] at h3
  exact absurd h3 (by decide)
theorem Sorted.surjB {m n k : Nat} {D : BookDrawing m n k} {K : Circ m n} {x y : Nat → Nat} (h : Sorted D K x y) {i : Nat} (hi : i < n) : ∃ b, b < n ∧ y b = i := by
  refine Classical.byContradiction fun h2 => ?_
  have h3 := h.sb fun j => if j = i then 1 else 0
  rw [S_eq_zero fun a ha => ite_eq_right fun h4 => h2 ⟨a, ha, h4⟩, S_single (fun _ => 1) hi] at h3
  exact absurd h3 (by decide)

/-- Among two consecutive vertices there is one of each part. -/
theorem alternating_step {D : BookDrawing n n k} (h : Alternating D) {K : Circ n n} {x y : Nat → Nat} (hS : Sorted D K x y) {t : Nat} (ht : t + 2 ≤ n + n) : K.c (t + 2) = K.c t + 1 := by
  have h1 := K.tot t
  have h2 := K.tot (t + 1)
  have h3 : K.c (t + 2) + K.d (t + 2) = t + 2 := K.tot (t + 2)
  have c2 := Circ.c_le (K := K) ht
  have d2 := Circ.d_le (K := K) ht
  have h0 : (K.c (t + 2) = K.c (t + 1) + 1 ∧ K.pa (K.c (t + 1)) = t + 1) ∨ (K.d (t + 2) = K.d (t + 1) + 1 ∧ K.pb (K.d (t + 1)) = t + 1) := K.step (t + 1)
  rcases K.step t with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rcases h0 with ⟨h6, h7⟩ | ⟨h6, h7⟩
  · -- two a-vertices
    exfalso
    have b1 : K.c t < n := by omega
    have b2 : K.c (t + 1) < n := by omega
    have h8 := (hS.aa _ _ b1 b2).1 (by omega)
    rw [posA_eq D (hS.ha _ b1), posA_eq D (hS.ha _ b2)] at h8
    obtain ⟨p, h9, h10⟩ := h.1 _ _ h8
    obtain ⟨b, hb, e⟩ := hS.surjB p.isLt
    have e' : (⟨y b, hS.hb b hb⟩ : Fin n) = p := Fin.ext e
    have h11 := (hS.ab _ b b1 hb).2 (by rw [posA_eq D (hS.ha _ b1), posB_eq D (hS.hb b hb), e']; exact h9)
    have h12 := mt (hS.ab _ b b2 hb).1 (by rw [posA_eq D (hS.ha _ b2), posB_eq D (hS.hb b hb), e']; omega)
    have h13 := K.pa_ne_pb (K.c (t + 1)) b
    omega
  · omega
  · omega
  · -- two b-vertices
    exfalso
    have b1 : K.d t < n := by omega
    have b2 : K.d (t + 1) < n := by omega
    have h8 := (hS.bb _ _ b1 b2).1 (by omega)
    rw [posB_eq D (hS.hb _ b1), posB_eq D (hS.hb _ b2)] at h8
    obtain ⟨i, h9, h10⟩ := h.2 _ _ h8
    obtain ⟨a, ha, e⟩ := hS.surjA i.isLt
    have e' : (⟨x a, hS.ha a ha⟩ : Fin n) = i := Fin.ext e
    have h11 := (hS.ab a _ ha b2).2 (by rw [posA_eq D (hS.ha a ha), posB_eq D (hS.hb _ b2), e']; exact h10)
    have h12 := mt (hS.ab a _ ha b1).1 (by rw [posA_eq D (hS.ha a ha), posB_eq D (hS.hb _ b1), e']; omega)
    have h13 := K.pa_ne_pb a (K.d t)
    omega
/-- the numbers of a-vertices and b-vertices before all positions -/
theorem alternating_count {D : BookDrawing n n k} (h : Alternating D) {K : Circ n n} {x y : Nat → Nat} (hS : Sorted D K x y) (hn : 0 < n) :
    ∃ e, e ≤ 1 ∧ ∀ t, t ≤ 4 * n → K.c t = (t + e) / 2 := by
  have h0 := K.zero
  have h1 : K.c 1 ≤ 1 := by have := K.tot 1; omega
  have h2 : ∀ t, t + 1 ≤ n + n → K.c t = (t + K.c 1) / 2 ∧ K.c (t + 1) = (t + 1 + K.c 1) / 2 := fun t => by
    induction t with
    | zero => intro _; rw [h0.1]; exact ⟨by omega, by rw [Nat.zero_add]; omega⟩
    | succ t ih =>
      intro h3
      have h4 := ih (by omega)
      have h5 := alternating_step h hS (t := t) (by omega)
      exact ⟨h4.2, by show K.c (t + 2) = _; omega⟩
  have h3 : ∀ t, t ≤ n + n → K.c t = (t + K.c 1) / 2 := fun t ht => by
    by_cases h4 : t + 1 ≤ n + n
    · exact (h2 t h4).1
    · have h5 := (h2 (n + n - 1) (by omega)).2
      rw [show n + n - 1 + 1 = t by omega] at h5; exact h5
  refine ⟨K.c 1, h1, fun t ht => ?_⟩
  by_cases h4 : t ≤ n + n
  · exact h3 t h4
  · have h5 := h3 (t - (n + n)) (by omega)
    have h6 := K.c_per (t - (n + n))
    rw [Nat.sub_add_cancel (by omega)] at h6
    omega

/-- the terms of the first arcs -/
theorem S_squares : ∀ s : Nat, 6 * S s (fun t => ((s - t : Nat) : Int) * ((s - t : Nat) : Int)) = s * (s + 1) * (2 * s + 1)
  | 0 => rfl
  | s + 1 => by
    rw [S_succ', S_ext (G := fun t => ((s - t : Nat) : Int) * ((s - t : Nat) : Int)) fun t => by rw [Nat.add_sub_add_right], Int.mul_add, S_squares s]
    push_cast; grind
theorem S_squares_le (hs : s ≤ n) : 6 * S n (fun t => ((s - t : Nat) : Int) * ((s - t : Nat) : Int)) = s * (s + 1) * (2 * s + 1) := by
  obtain ⟨e, rfl⟩ : ∃ e, n = s + e := ⟨n - s, by omega⟩
  rw [S_append, S_eq_zero (n := e) fun i _ => by rw [show s - (s + i) = 0 by omega]; rfl, Int.add_zero, S_squares]

theorem alternating_Phi {D : BookDrawing n n k} (h : Alternating D) {K : Circ n n} {x y : Nat → Nat} (hS : Sorted D K x y) (hn : 0 < n) (d : Nat) (hd : d + 1 ≤ n) :
    3 * Phi K (d + 1) d = n * ((d + 1) * (d + 2) * (2 * d + 3)) := by
  obtain ⟨e, he, hc⟩ := alternating_count h hS hn
  obtain ⟨G, hG⟩ : ∃ G : Nat → Int, G = fun t => ((d + 1 - t : Nat) : Int) * ((d + 1 - t : Nat) : Int) := ⟨_, rfl⟩
  have hsum : 6 * S n G = (d + 1) * (d + 2) * (2 * d + 3) := by
    rw [hG, S_squares_le hd]; push_cast; grind
  have pA : ∀ a, a < n → K.pa a + e = 2 * a + 1 := fun a ha => by
    have h1 := K.c_pa a
    have h2 := K.pa_bound ha
    rw [hc _ (by omega), hc _ (by omega)] at h1; omega
  have pB : ∀ b, b < n → K.pb b = 2 * b + e := fun b hb => by
    have h1 := K.d_pb b
    have h2 := K.pb_bound hb
    have h3 := K.tot (K.pb b)
    have h4 := K.tot (K.pb b + 1)
    rw [hc _ (by omega)] at h3 h4; omega
  have dt : ∀ t, t ≤ 4 * n → K.d t = t - (t + e) / 2 := fun t ht => by have := K.tot t; have := hc t ht; omega
  have h0 : ∀ a b, a < n → b < n → phi K (d + 1) d 0 a b = G (if a + 1 - e ≤ b then b - (a + 1 - e) else b + n - (a + 1 - e)) := fun a b ha hb => by
    have h1 := pA a ha
    have h2 := pB b hb
    rw [hG]
    unfold phi Circ.ia Circ.jb Circ.en Circ.st
    simp only [ite_true]
    by_cases h3 : K.pa a < K.pb b
    · rw [ite_eq_left h3, ite_eq_left (by omega), hc _ (by omega), hc _ (by omega), dt _ (by omega), dt _ (by omega)]
      congr 1 <;> omega
    · rw [ite_eq_right h3, ite_eq_right (by omega), hc _ (by omega), hc _ (by omega), dt _ (by omega), dt _ (by omega)]
      congr 1 <;> omega
  have h1 : ∀ a b, a < n → b < n → phi K (d + 1) d 1 a b = G (if b + e ≤ a then a - (b + e) else a + n - (b + e)) := fun a b ha hb => by
    have h1 := pA a ha
    have h2 := pB b hb
    rw [hG]
    unfold phi Circ.ia Circ.jb Circ.en Circ.st
    simp only [Nat.one_ne_zero, ite_false]
    by_cases h3 : K.pb b < K.pa a
    · rw [ite_eq_left h3, ite_eq_left (by omega), hc _ (by omega), hc _ (by omega), dt _ (by omega), dt _ (by omega)]
      congr 1 <;> omega
    · rw [ite_eq_right h3, ite_eq_right (by omega), hc _ (by omega), hc _ (by omega), dt _ (by omega), dt _ (by omega)]
      congr 1 <;> omega
  have e0 : (S n fun a => S n fun b => phi K (d + 1) d 0 a b) = n * S n G := by
    rw [← S_const]
    exact S_congr fun a ha => (S_congr fun b hb => h0 a b ha hb).trans (S_rot (by omega) G)
  have e1 : (S n fun a => S n fun b => phi K (d + 1) d 1 a b) = n * S n G := by
    rw [S_comm, ← S_const]
    exact S_congr fun b hb => (S_congr fun a ha => h1 a b ha hb).trans (S_rot (by omega) G)
  have e2 : Phi K (d + 1) d = (S n fun a => S n fun b => phi K (d + 1) d 0 a b) + S n fun a => S n fun b => phi K (d + 1) d 1 a b := by
    show (0 : Int) + _ + _ = _; rw [Int.zero_add]
  rw [e2, e0, e1, ← hsum]; grind

/-- **The lower bound if the vertices of the two parts alternate.** -/
theorem alternating_bound (hk : 2 ≤ k) (D : BookDrawing n n k) (h : Alternating D) (hs : k * s ≤ n) :
    6 * ((s : Int) * s) * (n * n) + 3 * k * (s * s) * ((s + 1) * (s + 1)) + (k - 2) * n * s * (s + 1) * (2 * s + 1) ≤ 6 * (crossings D : Int) + 6 * k * (s * s) * (s + 1) * n := by
  rcases Nat.eq_zero_or_pos s with h1 | h1
  · subst h1; simp; omega
  obtain ⟨d, rfl⟩ : ∃ d, s = d + 1 := ⟨s - 1, by omega⟩
  have h3 : 2 * (d + 1) ≤ k * (d + 1) := Nat.mul_le_mul_right (d + 1) hk
  obtain ⟨K, x, y, hS⟩ := exists_sorted D (by omega) (by omega)
  have h5 := drawing_bound D (p := d + 1) (d := d) (by omega) (by omega) hS
  have h6 := alternating_Phi h hS (by omega) d (by omega)
  generalize Phi K (d + 1) d = Φ at *
  obtain ⟨e, rfl⟩ : ∃ e, k = e + 2 := ⟨k - 2, by omega⟩
  push_cast at h5 ⊢
  have h7 : (e : Int) * (3 * Φ) = e * (n * ((d + 1) * (d + 2) * (2 * d + 3))) := by rw [h6]
  grind
end BookCrossing.Order
