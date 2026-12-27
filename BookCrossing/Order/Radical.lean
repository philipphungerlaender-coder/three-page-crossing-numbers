import BookCrossing.Order.Window
/-! # The radical of the form

Let `u` lie in the radical. If the potentials of certain products of linear factors, one for every arc between an a-vertex and a b-vertex with less than `p` a-vertices and at most `d` b-vertices inside, have the right values at some points,
then `u` satisfies the moment conditions. -/
namespace BookCrossing.Order

variable {m n p d X : Nat} {u : Nat → Nat → Int → Int → Int} {h : Int → Int → Int} {K : Circ m n}
/-- the potential at the position `t` has the same values as the potentials at the vertices -/
def Good (K : Circ m n) (X : Nat) (u : Nat → Nat → Int → Int → Int) (t : Nat) (h : Int → Int → Int) : Prop :=
  ∀ a b, a < m → b < n → K.R X u h t a (X * b) = K.R X u h (K.pa a) a (X * b)

theorem R_add (h h' : Int → Int → Int) (t : Nat) (y v : Int) : K.R X u (fun y v => h y v + h' y v) t y v = K.R X u h t y v + K.R X u h' t y v := by
  have h1 : ∀ a : Nat, dA n X u (fun y v => h y v + h' y v) a y v = dA n X u h a y v + dA n X u h' a y v := fun a => by
    unfold dA
    rw [S_ext (G := fun b => (v - X * b) * (h a (X * b) * u a b y v) + (v - X * b) * (h' a (X * b) * u a b y v)) fun b => by grind, S_add]; grind
  have h2 : ∀ b : Nat, dB m X u (fun y v => h y v + h' y v) b y v = dB m X u h b y v + dB m X u h' b y v := fun b => by
    unfold dB
    rw [S_ext (G := fun a => (y - a) * (h a (X * b) * u a b y v) + (y - a) * (h' a (X * b) * u a b y v)) fun a => by grind, S_add]; grind
  unfold Circ.R
  simp only [h1, h2, S_add]; omega
theorem R_smul (c : Int) (h : Int → Int → Int) (t : Nat) (y v : Int) : K.R X u (fun y v => c * h y v) t y v = c * K.R X u h t y v := by
  have h1 : ∀ a : Nat, dA n X u (fun y v => c * h y v) a y v = c * dA n X u h a y v := fun a => by
    unfold dA
    rw [S_ext (G := fun b => c * ((v - X * b) * (h a (X * b) * u a b y v))) fun b => by grind, S_mul]; grind
  have h2 : ∀ b : Nat, dB m X u (fun y v => c * h y v) b y v = c * dB m X u h b y v := fun b => by
    unfold dB
    rw [S_ext (G := fun a => c * ((y - a) * (h a (X * b) * u a b y v))) fun a => by grind, S_mul]; grind
  unfold Circ.R
  simp only [h1, h2, S_mul]; grind
theorem Good.add {t : Nat} {h h' : Int → Int → Int} (hg : Good K X u t h) (hg' : Good K X u t h') : Good K X u t fun y v => h y v + h' y v := fun a b ha hb => by
  rw [R_add, R_add, hg a b ha hb, hg' a b ha hb]
theorem Good.smul {t : Nat} (c : Int) {h : Int → Int → Int} (hg : Good K X u t h) : Good K X u t fun y v => c * h y v := fun a b ha hb => by
  rw [R_smul, R_smul, hg a b ha hb]
theorem Good.cancel {t : Nat} (c : Int) {h : Int → Int → Int} (hc : c ≠ 0) (hg : Good K X u t fun y v => c * h y v) : Good K X u t h := fun a b ha hb => by
  have h1 := hg a b ha hb
  rw [R_smul, R_smul] at h1
  exact Int.eq_of_mul_eq_mul_left hc h1
theorem Good.zero {t : Nat} (h0 : ∀ y v, h y v = 0) : Good K X u t h := fun a b _ _ => by
  have : h = fun y v => 0 * h y v := funext fun y => funext fun v => by rw [h0]; rfl
  rw [this, R_smul, R_smul]; simp

/-- The potential is constant on an arc on which `h` vanishes. -/
theorem R_const {s r : Nat} (h1 : ∀ a, K.c (s + 1) ≤ a → a < K.c r → ∀ v, h (a % m : Nat) v = 0) (h2 : ∀ b, K.d (s + 1) ≤ b → b < K.d r → ∀ y, h y (X * (b % n : Nat)) = 0) :
    ∀ k, s + 1 + k ≤ r → ∀ y v, K.R X u h (s + 1 + k) y v = K.R X u h (s + 1) y v
  | 0, _, _, _ => rfl
  | k + 1, hk, y, v => by
    have ih := R_const h1 h2 k (by omega) y v
    have hc := K.c_mono (show s + 1 ≤ s + 1 + k by omega)
    have hd := K.d_mono (show s + 1 ≤ s + 1 + k by omega)
    have hc' := K.c_mono (show s + 1 + k + 1 ≤ r by omega)
    have hd' := K.d_mono (show s + 1 + k + 1 ≤ r by omega)
    show K.R X u h (s + 1 + k + 1) y v = _
    rcases K.step (s + 1 + k) with h3 | h3
    · rw [K.R_a h3.1, ih]
      have : dA n X u h (K.c (s + 1 + k) % m) y v = 0 := by
        unfold dA
        rw [S_eq_zero fun b _ => by rw [h1 _ hc (by omega)]; simp]; simp
      omega
    · rw [K.R_b h3.1, ih]
      have : dB m X u h (K.d (s + 1 + k) % n) y v = 0 := by
        unfold dB
        rw [S_eq_zero fun a _ => by rw [h2 _ hd (by omega)]; simp]; simp
      omega
theorem R_mod_a (a : Nat) (y v : Int) : K.R X u h (K.pa a) y v = K.R X u h (K.pa (a % m)) y v := by
  rw [K.pa_mod a, K.R_per_mul]
theorem R_mod_b (b : Nat) (y v : Int) : K.R X u h (K.pb b) y v = K.R X u h (K.pb (b % n)) y v := by
  rw [K.pb_mod b, K.R_per_mul]
/-- the right values in the rows of the a-vertices of a closed arc -/
theorem row {s r t : Nat} (h1 : ∀ a, K.c (s + 1) ≤ a → a < K.c r → ∀ v, h (a % m : Nat) v = 0) (h2 : ∀ b, K.d (s + 1) ≤ b → b < K.d r → ∀ y, h y (X * (b % n : Nat)) = 0)
    (ht : s + 1 ≤ t) (ht' : t ≤ r) {a : Nat} (ha : K.c s ≤ a) (ha' : a < K.c (r + 1)) (v : Int) :
    K.R X u h t (a % m : Nat) v = K.R X u h (K.pa (a % m)) (a % m : Nat) v := by
  have c1 : ∀ t, s + 1 ≤ t → t ≤ r → ∀ y v, K.R X u h t y v = K.R X u h (s + 1) y v := fun t h3 h4 y v => by
    have := R_const (u := u) h1 h2 (t - (s + 1)) (by omega) y v
    rwa [show s + 1 + (t - (s + 1)) = t by omega] at this
  have h3 := K.pa_lt.2 ha'
  have h4 : s ≤ K.pa a := Nat.le_of_not_lt fun h5 => by have := K.pa_lt.1 h5; omega
  rw [← R_mod_a, c1 t ht ht']
  by_cases e : s + 1 ≤ K.pa a
  · rw [c1 _ e (by omega)]
  · have h5 : K.pa a = s := by omega
    have h6 := K.c_pa a
    rw [h5] at h6 ⊢
    rw [K.R_a (by omega), h6.1]
    unfold dA; simp
theorem col {s r t : Nat} (hu : Rad K p d X u) (hh : Q2 p (d + 1) h)
    (h1 : ∀ a, K.c (s + 1) ≤ a → a < K.c r → ∀ v, h (a % m : Nat) v = 0) (h2 : ∀ b, K.d (s + 1) ≤ b → b < K.d r → ∀ y, h y (X * (b % n : Nat)) = 0)
    (ht : s + 1 ≤ t) (ht' : t ≤ r) (hn : 0 < n) {b : Nat} (hb : K.d s ≤ b) (hb' : b < K.d (r + 1)) {a : Nat} (ha : a < m) :
    K.R X u h t a (X * (b % n : Nat)) = K.R X u h (K.pa a) a (X * (b % n : Nat)) := by
  have c1 : ∀ t, s + 1 ≤ t → t ≤ r → ∀ y v, K.R X u h t y v = K.R X u h (s + 1) y v := fun t h3 h4 y v => by
    have := R_const (u := u) h1 h2 (t - (s + 1)) (by omega) y v
    rwa [show s + 1 + (t - (s + 1)) = t by omega] at this
  have h3 := K.pb_lt.2 hb'
  have h4 : s ≤ K.pb b := Nat.le_of_not_lt fun h5 => by have := K.pb_lt.1 h5; omega
  rw [hu.ends hh ha (Nat.mod_lt b hn), ← R_mod_b, c1 t ht ht']
  by_cases e : s + 1 ≤ K.pb b
  · rw [c1 _ e (by omega)]
  · have h5 : K.pb b = s := by omega
    have h6 := K.d_pb b
    rw [h5] at h6 ⊢
    rw [K.R_b (by omega), h6.1]
    unfold dB; simp
/-- enough good rows -/
theorem good_of_rows (hF : Fpoly m n p d u) (hu : Rad K p d X u) (hh : Q2 p (d + 1) h) (hp : p < m) (hn : 0 < n) {t k : Nat}
    (H : ∀ i, i ≤ p → ∀ b, b < n → K.R X u h t ((k + i) % m : Nat) (X * b) = K.R X u h (K.pa ((k + i) % m)) ((k + i) % m : Nat) (X * b)) : Good K X u t h := by
  intro a b ha hb
  have h1 : P1 (p + 1) fun y => K.R X u h t y (X * b) - K.R X u h (K.pb b) y (X * b) := (hF.left K (by omega) hn t _).sub (hF.left K (by omega) hn _ _)
  have h2 := h1.zeros (fun i => ((k + i) % m : Nat)) (fun i j hi hj e => mod_inj (Int.ofNat_inj.1 e) (by omega) (by omega)) (fun i hi => by
    rw [H i (by omega) b hb, hu.ends hh (Nat.mod_lt _ (by omega)) hb]; omega) a
  rw [hu.ends hh ha hb]; omega
/-- enough good columns -/
theorem good_of_cols (hF : Fpoly m n p d u) (hm : 0 < m) (hn : d + 1 < n) (hX : 1 ≤ X) {t k : Nat} {a : Nat}
    (H : ∀ i, i ≤ d + 1 → K.R X u h t a (X * ((k + i) % n : Nat)) = K.R X u h (K.pa a) a (X * ((k + i) % n : Nat))) (v : Int) :
    K.R X u h t a v = K.R X u h (K.pa a) a v := by
  have h1 : P1 (d + 2) fun v => K.R X u h t a v - K.R X u h (K.pa a) a v := (hF.right K hm (by omega) t _).sub (hF.right K hm (by omega) _ _)
  have h2 := h1.zeros (fun i => X * ((k + i) % n : Nat)) (fun i j hi hj e => mod_inj (Int.ofNat_inj.1 (Int.eq_of_mul_eq_mul_left (by omega) e)) (by omega) (by omega)) (fun i hi => by
    rw [H i (by omega)]; omega) v
  omega

/-- the product of the linear factors of all vertices between the positions `s` and `r` -/
def arcD (K : Circ m n) (X s r : Nat) (y v : Int) : Int :=
  lp (fun e => ((K.c (s + 1) + e) % m : Nat)) (K.c r - K.c (s + 1)) y * lp (fun e => X * ((K.d (s + 1) + e) % n : Nat)) (K.d r - K.d (s + 1)) v
/-- the conditions for the arc between the positions `s` and `r` -/
def ArcCond (K : Circ m n) (p d X : Nat) (u : Nat → Nat → Int → Int → Int) (s r : Nat) : Prop :=
  ∀ k k', k < p - (K.c r - K.c (s + 1)) → k' < d + 1 - (K.d r - K.d (s + 1)) →
    K.R X u (arcD K X s r) r ((K.c (r + 1) + k) % m : Nat) (X * ((K.d (r + 1) + k') % n : Nat))
      = K.R X u (arcD K X s r) (K.pa ((K.c (r + 1) + k) % m)) ((K.c (r + 1) + k) % m : Nat) (X * ((K.d (r + 1) + k') % n : Nat))
theorem arcD_a {s r : Nat} (a : Nat) (h : K.c (s + 1) ≤ a) (h' : a < K.c r) (v : Int) : arcD K X s r (a % m : Nat) v = 0 := by
  unfold arcD
  have := lp_zero (z := fun e => ((K.c (s + 1) + e) % m : Nat)) (i := K.c r - K.c (s + 1)) (j := a - K.c (s + 1)) (by omega)
  rw [Nat.add_sub_cancel' h] at this
  rw [this]; simp
theorem arcD_b {s r : Nat} (b : Nat) (h : K.d (s + 1) ≤ b) (h' : b < K.d r) (y : Int) : arcD K X s r y (X * (b % n : Nat)) = 0 := by
  unfold arcD
  have := lp_zero (z := fun e => X * ((K.d (s + 1) + e) % n : Nat)) (i := K.d r - K.d (s + 1)) (j := b - K.d (s + 1)) (by omega)
  rw [Nat.add_sub_cancel' h] at this
  rw [this]; simp
theorem arcD_poly {s r : Nat} (h : K.c r - K.c (s + 1) < p) (h' : K.d r - K.d (s + 1) < d + 1) : Q2 p (d + 1) (arcD K X s r) :=
  Q2.prod ((lp_poly _ _).mono (by omega)) ((lp_poly _ _).mono (by omega))
/-- the product for an arc between two vertices of different kinds -/
theorem good_arcD (hF : Fpoly m n p d u) (hu : Rad K p d X u) (hp : p < m) (hn : d + 1 < n) (hX : 1 ≤ X) {s r t : Nat} (ht : s + 1 ≤ t) (ht' : t ≤ r)
    (hc : K.c r - K.c (s + 1) < p) (hd : K.d r - K.d (s + 1) < d + 1) (hs : K.c (r + 1) + K.c (s + 1) = K.c r + K.c s + 1) (hA : ArcCond K p d X u s r) :
    Good K X u t (arcD K X s r) := by
  have mc := K.c_mono (show s + 1 ≤ r by omega)
  have md := K.d_mono (show s + 1 ≤ r by omega)
  have t1 := K.tot s
  have t2 := K.tot (s + 1)
  have t3 := K.tot r
  have t4 := K.tot (r + 1)
  have hD := arcD_poly (X := X) hc hd
  have c1 : ∀ y v, K.R X u (arcD K X s r) t y v = K.R X u (arcD K X s r) r y v := fun y v => by
    have e := fun k => R_const (K := K) (X := X) (u := u) (s := s) (r := r) arcD_a arcD_b k
    have e1 := e (t - (s + 1)) (by omega) y v
    have e2 := e (r - (s + 1)) (by omega) y v
    rw [show s + 1 + (t - (s + 1)) = t by omega] at e1
    rw [show s + 1 + (r - (s + 1)) = r by omega] at e2
    rw [e1, e2]
  refine good_of_rows hF hu hD hp (by omega) (k := K.c s) fun i hi b hb => ?_
  by_cases h1 : K.c s + i < K.c (r + 1)
  · exact row arcD_a arcD_b ht ht' (by omega) h1 _
  · obtain ⟨k, hk⟩ : ∃ k, K.c s + i = K.c (r + 1) + k := ⟨K.c s + i - K.c (r + 1), by omega⟩
    rw [hk]
    refine good_of_cols hF (by omega) hn hX (k := K.d s) (fun i' hi' => ?_) _
    by_cases h2 : K.d s + i' < K.d (r + 1)
    · exact col hu hD arcD_a arcD_b ht ht' (by omega) (by omega) h2 (Nat.mod_lt _ (by omega))
    · obtain ⟨k', hk'⟩ : ∃ k', K.d s + i' = K.d (r + 1) + k' := ⟨K.d s + i' - K.d (r + 1), by omega⟩
      rw [hk', c1]
      exact hA k k' (by omega) (by omega)

theorem range_conv {P : Nat → Prop} {A C : Nat} (h : ∀ k, k < C - A → P (A + k)) (a : Nat) (h1 : A ≤ a) (h2 : a < C) : P a := by
  have := h (a - A) (by omega)
  rwa [Nat.add_sub_cancel' h1] at this
theorem mark_a_ne {m k i j : Nat} (hi : i < m) (hj : j < m) (h : i ≠ j) : (((k + i) % m : Nat) : Int) ≠ ((k + j) % m : Nat) := fun e => h (mod_inj (Int.ofNat_inj.1 e) hi hj)
theorem mark_b_ne {n X k i j : Nat} (hX : 1 ≤ X) (hi : i < n) (hj : j < n) (h : i ≠ j) : (X : Int) * ((k + i) % n : Nat) ≠ X * ((k + j) % n : Nat) :=
  fun e => h (mod_inj (Int.ofNat_inj.1 (Int.eq_of_mul_eq_mul_left (by omega) e)) hi hj)

/-- The potential of every polynomial that vanishes at the vertices of an arc has the right values. -/
theorem good_arc (hF : Fpoly m n p d u) (hu : Rad K p d X u) (hp : p < m) (hn : d + 1 < n) (hX : 1 ≤ X) {t : Nat}
    (hA : ∀ s r, s < r → K.c (r + 1) + K.c (s + 1) = K.c r + K.c s + 1 → K.c r - K.c (s + 1) < p → K.d r - K.d (s + 1) < d + 1 → ArcCond K p d X u s r) :
    ∀ N s r, N ≤ s → s + 1 ≤ t → t ≤ r → p + d + 1 ≤ N + (r - (s + 1)) → ∀ h, Q2 p (d + 1) h → (∀ a, K.c (s + 1) ≤ a → a < K.c r → ∀ v, h (a % m : Nat) v = 0) →
      (∀ b, K.d (s + 1) ≤ b → b < K.d r → ∀ y, h y (X * (b % n : Nat)) = 0) → Good K X u t h := by
  intro N
  induction N with
  | zero =>
    intro s r _ hs hr hN h hh h1 h2
    have := K.tot r
    have := K.tot (s + 1)
    by_cases hc : p ≤ K.c r - K.c (s + 1)
    · refine Good.zero fun y v => (hh.left v).zeros (fun i => ((K.c (s + 1) + i) % m : Nat)) (fun i j hi hj e => mod_inj (Int.ofNat_inj.1 e) (by omega) (by omega)) (fun i hi => h1 _ (by omega) (by omega) v) y
    · refine Good.zero fun y v => (hh.right y).zeros (fun i => X * ((K.d (s + 1) + i) % n : Nat))
        (fun i j hi hj e => mod_inj (Int.ofNat_inj.1 (Int.eq_of_mul_eq_mul_left (by omega) e)) (by omega) (by omega)) (fun i hi => h2 _ (by omega) (by omega) y) v
  | succ N ih =>
    intro s r hNs hs hr hN h hh h1 h2
    have t1 := K.tot s
    have t2 := K.tot (s + 1)
    have t3 := K.tot r
    have t4 := K.tot (r + 1)
    have mc := K.c_mono (show s + 1 ≤ r by omega)
    have md := K.d_mono (show s + 1 ≤ r by omega)
    by_cases hc : p ≤ K.c r - K.c (s + 1)
    · refine Good.zero fun y v => (hh.left v).zeros (fun i => ((K.c (s + 1) + i) % m : Nat)) (fun i j hi hj e => mod_inj (Int.ofNat_inj.1 e) (by omega) (by omega)) (fun i hi => h1 _ (by omega) (by omega) v) y
    by_cases hd : d + 1 ≤ K.d r - K.d (s + 1)
    · refine Good.zero fun y v => (hh.right y).zeros (fun i => X * ((K.d (s + 1) + i) % n : Nat))
        (fun i j hi hj e => mod_inj (Int.ofNat_inj.1 (Int.eq_of_mul_eq_mul_left (by omega) e)) (by omega) (by omega)) (fun i hi => h2 _ (by omega) (by omega) y) v
    -- one more vertex on the right-hand side or on the left-hand side
    have right : ∀ h, Q2 p (d + 1) h → (∀ a, K.c (s + 1) ≤ a → a < K.c (r + 1) → ∀ v, h (a % m : Nat) v = 0) →
        (∀ b, K.d (s + 1) ≤ b → b < K.d (r + 1) → ∀ y, h y (X * (b % n : Nat)) = 0) → Good K X u t h := ih s (r + 1) (by omega) hs (by omega) (by omega)
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have left : ∀ h, Q2 p (d + 1) h → (∀ a, K.c (s' + 1) ≤ a → a < K.c r → ∀ v, h (a % m : Nat) v = 0) →
        (∀ b, K.d (s' + 1) ≤ b → b < K.d r → ∀ y, h y (X * (b % n : Nat)) = 0) → Good K X u t h := ih s' r (by omega) (by omega) hr (by omega)
    have a1 : ∀ k, k < K.c r - K.c (s' + 1 + 1) → ∀ v, h ((K.c (s' + 1 + 1) + k) % m : Nat) v = 0 := fun k hk => h1 _ (by omega) (by omega)
    have a2 : ∀ k, k < K.d r - K.d (s' + 1 + 1) → ∀ y, h y (X * ((K.d (s' + 1 + 1) + k) % n : Nat)) = 0 := fun k hk => h2 _ (by omega) (by omega)
    rcases K.step (s' + 1) with hs1 | hs1 <;> rcases K.step r with hr1 | hr1
    · -- two a-vertices
      by_cases hi : K.c r - K.c (s' + 1 + 1) + 1 < p
      · refine two_same (p := p) (q := d + 1) (G := Good K X u t) (fun _ _ g g' => g.add g') (fun c _ hc g => g.cancel c hc)
          (z := fun e => ((K.c (s' + 1 + 1) + e) % m : Nat)) (z' := fun e => X * ((K.d (s' + 1 + 1) + e) % n : Nat)) (i := K.c r - K.c (s' + 1 + 1)) (j := K.d r - K.d (s' + 1 + 1))
          (α := (K.c r % m : Nat)) (β := (K.c (s' + 1) % m : Nat)) hi (fun k hk => ?_) ?_ (fun h hh b1 b2 b3 => ?_) (fun h hh b1 b2 b3 => ?_) h hh a1 a2
        · have := mark_a_ne (m := m) (k := K.c (s' + 1 + 1)) (i := K.c r - K.c (s' + 1 + 1)) (j := k) (by omega) (by omega) (by omega)
          rwa [Nat.add_sub_cancel' mc] at this
        · have := mark_a_ne (m := m) (k := K.c (s' + 1)) (i := K.c r - K.c (s' + 1)) (j := 0) (by omega) (by omega) (by omega)
          rwa [Nat.add_sub_cancel' (by omega)] at this
        · refine right h hh (fun a h3 h4 => ?_) (fun b h3 h4 => range_conv (P := fun b => ∀ y, h y (X * (b % n : Nat)) = 0) b2 b h3 (by omega))
          by_cases e : a = K.c r
          · subst e; exact b3
          · exact range_conv (P := fun a => ∀ v, h (a % m : Nat) v = 0) b1 a h3 (by omega)
        · refine left h hh (fun a h3 h4 => ?_) (fun b h3 h4 => range_conv (P := fun b => ∀ y, h y (X * (b % n : Nat)) = 0) b2 b (by omega) h4)
          by_cases e : a = K.c (s' + 1)
          · subst e; exact b3
          · exact range_conv (P := fun a => ∀ v, h (a % m : Nat) v = 0) b1 a (by omega) h4
      · exact good_of_rows hF hu hh hp (by omega) (k := K.c (s' + 1)) fun i hi' b _ => row h1 h2 hs hr (by omega) (by omega) _
    · -- an a-vertex and a b-vertex
      refine two_mixed (p := p) (q := d + 1) (G := Good K X u t) (fun _ _ g g' => g.add g') (fun c _ hc g => g.cancel c hc)
        (z := fun e => ((K.c (s' + 1 + 1) + e) % m : Nat)) (z' := fun e => X * ((K.d (s' + 1 + 1) + e) % n : Nat)) (i := K.c r - K.c (s' + 1 + 1)) (j := K.d r - K.d (s' + 1 + 1))
        (α := (K.c (s' + 1) % m : Nat)) (β := X * (K.d r % n : Nat)) (by omega) (by omega) (fun k hk => ?_) (fun k hk => ?_) (fun h hh b1 b2 b3 => ?_) (fun h hh b1 b2 b3 => ?_)
        (good_arcD hF hu hp hn hX hs hr (by omega) (by omega) (by omega) (hA _ _ (by omega) (by omega) (by omega) (by omega))) (fun c _ g => g.smul c) h hh a1 a2
      · have := mark_a_ne (m := m) (k := K.c (s' + 1)) (i := 0) (j := 1 + k) (by omega) (by omega) (by omega)
        rwa [← Nat.add_assoc, ← hs1.1] at this
      · have := mark_b_ne (n := n) (k := K.d (s' + 1 + 1)) (i := K.d r - K.d (s' + 1 + 1)) (j := k) hX (by omega) (by omega) (by omega)
        rwa [Nat.add_sub_cancel' md] at this
      · refine left h hh (fun a h3 h4 => ?_) (fun b h3 h4 => range_conv (P := fun b => ∀ y, h y (X * (b % n : Nat)) = 0) b2 b (by omega) h4)
        by_cases e : a = K.c (s' + 1)
        · subst e; exact b3
        · exact range_conv (P := fun a => ∀ v, h (a % m : Nat) v = 0) b1 a (by omega) h4
      · refine right h hh (fun a h3 h4 => range_conv (P := fun a => ∀ v, h (a % m : Nat) v = 0) b1 a h3 (by omega)) (fun b h3 h4 => ?_)
        by_cases e : b = K.d r
        · subst e; exact b3
        · exact range_conv (P := fun b => ∀ y, h y (X * (b % n : Nat)) = 0) b2 b h3 (by omega)
    · -- a b-vertex and an a-vertex
      refine two_mixed (p := p) (q := d + 1) (G := Good K X u t) (fun _ _ g g' => g.add g') (fun c _ hc g => g.cancel c hc)
        (z := fun e => ((K.c (s' + 1 + 1) + e) % m : Nat)) (z' := fun e => X * ((K.d (s' + 1 + 1) + e) % n : Nat)) (i := K.c r - K.c (s' + 1 + 1)) (j := K.d r - K.d (s' + 1 + 1))
        (α := (K.c r % m : Nat)) (β := X * (K.d (s' + 1) % n : Nat)) (by omega) (by omega) (fun k hk => ?_) (fun k hk => ?_) (fun h hh b1 b2 b3 => ?_) (fun h hh b1 b2 b3 => ?_)
        (good_arcD hF hu hp hn hX hs hr (by omega) (by omega) (by omega) (hA _ _ (by omega) (by omega) (by omega) (by omega))) (fun c _ g => g.smul c) h hh a1 a2
      · have := mark_a_ne (m := m) (k := K.c (s' + 1 + 1)) (i := K.c r - K.c (s' + 1 + 1)) (j := k) (by omega) (by omega) (by omega)
        rwa [Nat.add_sub_cancel' mc] at this
      · have := mark_b_ne (n := n) (k := K.d (s' + 1)) (i := 0) (j := 1 + k) hX (by omega) (by omega) (by omega)
        rwa [← Nat.add_assoc, ← hs1.1] at this
      · refine right h hh (fun a h3 h4 => ?_) (fun b h3 h4 => range_conv (P := fun b => ∀ y, h y (X * (b % n : Nat)) = 0) b2 b h3 (by omega))
        by_cases e : a = K.c r
        · subst e; exact b3
        · exact range_conv (P := fun a => ∀ v, h (a % m : Nat) v = 0) b1 a h3 (by omega)
      · refine left h hh (fun a h3 h4 => range_conv (P := fun a => ∀ v, h (a % m : Nat) v = 0) b1 a (by omega) h4) (fun b h3 h4 => ?_)
        by_cases e : b = K.d (s' + 1)
        · subst e; exact b3
        · exact range_conv (P := fun b => ∀ y, h y (X * (b % n : Nat)) = 0) b2 b (by omega) h4
    · -- two b-vertices
      by_cases hj : K.d r - K.d (s' + 1 + 1) + 1 < d + 1
      · refine two_same (p := d + 1) (q := p) (G := fun h => Good K X u t fun y v => h v y) (fun _ _ g g' => g.add g') (fun c _ hc g => g.cancel c hc)
          (z := fun e => X * ((K.d (s' + 1 + 1) + e) % n : Nat)) (z' := fun e => ((K.c (s' + 1 + 1) + e) % m : Nat)) (i := K.d r - K.d (s' + 1 + 1)) (j := K.c r - K.c (s' + 1 + 1))
          (α := X * (K.d r % n : Nat)) (β := X * (K.d (s' + 1) % n : Nat)) hj (fun k hk => ?_) ?_ (fun h hh b1 b2 b3 => ?_) (fun h hh b1 b2 b3 => ?_) (fun y v => h v y) hh.swap a2 a1
        · have := mark_b_ne (n := n) (k := K.d (s' + 1 + 1)) (i := K.d r - K.d (s' + 1 + 1)) (j := k) hX (by omega) (by omega) (by omega)
          rwa [Nat.add_sub_cancel' md] at this
        · have := mark_b_ne (n := n) (k := K.d (s' + 1)) (i := K.d r - K.d (s' + 1)) (j := 0) hX (by omega) (by omega) (by omega)
          rwa [Nat.add_sub_cancel' (by omega)] at this
        · refine right _ hh.swap (fun a h3 h4 => range_conv (P := fun a => ∀ v, h v (a % m : Nat) = 0) b2 a h3 (by omega)) (fun b h3 h4 => ?_)
          by_cases e : b = K.d r
          · subst e; exact b3
          · exact range_conv (P := fun b => ∀ y, h (X * (b % n : Nat)) y = 0) b1 b h3 (by omega)
        · refine left _ hh.swap (fun a h3 h4 => range_conv (P := fun a => ∀ v, h v (a % m : Nat) = 0) b2 a (by omega) h4) (fun b h3 h4 => ?_)
          by_cases e : b = K.d (s' + 1)
          · subst e; exact b3
          · exact range_conv (P := fun b => ∀ y, h (X * (b % n : Nat)) y = 0) b1 b (by omega) h4
      · intro a b ha hb
        exact good_of_cols hF (by omega) hn hX (k := K.d (s' + 1)) (fun i hi => col hu hh h1 h2 hs hr (by omega) (by omega) (by omega) ha) _
end BookCrossing.Order
