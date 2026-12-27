import BookCrossing.Order.Second
/-! # The skew-symmetric form -/
namespace BookCrossing.Order
variable {m n p d X : Nat}

theorem S_swap4 (F : Nat → Nat → Nat → Nat → Int) (p q m n : Nat) :
    S p (fun i => S q fun j => S m fun a => S n fun b => F i j a b) = S m fun a => S n fun b => S p fun i => S q fun j => F i j a b := by
  have h1 : ∀ i, S q (fun j => S m fun a => S n fun b => F i j a b) = S m fun a => S n fun b => S q fun j => F i j a b := fun i => by
    rw [S_comm (fun j a => S n fun b => F i j a b)]
    exact S_ext (fun a => S_comm (fun j b => F i j a b) n q) m
  rw [S_ext h1, S_comm (fun i a => S n fun b => S q fun j => F i j a b)]
  exact S_ext (fun a => S_comm (fun i b => S q fun j => F i j a b) n p) m
theorem S_mul2 (c : Int) (F : Nat → Nat → Int) (m n : Nat) : S m (fun a => S n fun b => c * F a b) = c * S m fun a => S n fun b => F a b := by
  rw [← S_mul]; exact S_ext (fun a => S_mul c (F a) n) m
theorem S_add2 (F G : Nat → Nat → Int) (m n : Nat) : S m (fun a => S n fun b => F a b + G a b) = (S m fun a => S n fun b => F a b) + S m fun a => S n fun b => G a b := by
  rw [← S_add]; exact S_ext (fun a => S_add (F a) (G a) n) m
theorem S_zero2 {F : Nat → Nat → Int} {m n : Nat} (h : ∀ a b, a < m → b < n → F a b = 0) : S m (fun a => S n fun b => F a b) = 0 :=
  S_eq_zero fun a ha => S_eq_zero fun b hb => h a b ha hb

/-- the form of the family `u` with the monomial `i, j` at the chord `a b` -/
def dual (K : Circ m n) (p d X : Nat) (L : Nat → Nat → Nat → Nat → Int) (a b i j : Nat) : Int :=
  S m fun a1 => S n fun b1 => K.J a1 b1 a b * ((((a1 : Int) - a) * ((X : Int) * b1 - X * b)) * (fam p d L a1 b1 a (X * b) * ((a1 : Int) ^ i * ((X : Int) * b1) ^ j)))
theorem dual_pair (K : Circ m n) (L : Nat → Nat → Nat → Nat → Int) (a b : Nat) (c : Nat → Nat → Int) :
    S p (fun i => S (d + 1) fun j => c i j * dual K p d X L a b i j)
      = S m fun a1 => S n fun b1 => K.J a1 b1 a b * ((((a1 : Int) - a) * ((X : Int) * b1 - X * b)) * (fam p d L a1 b1 a (X * b) * pv p (d + 1) c a1 (X * b1))) := by
  unfold dual
  have h1 : ∀ i j, c i j * S m (fun a1 => S n fun b1 => K.J a1 b1 a b * ((((a1 : Int) - a) * ((X : Int) * b1 - X * b)) * (fam p d L a1 b1 a (X * b) * ((a1 : Int) ^ i * ((X : Int) * b1) ^ j))))
      = S m fun a1 => S n fun b1 => c i j * (K.J a1 b1 a b * ((((a1 : Int) - a) * ((X : Int) * b1 - X * b)) * (fam p d L a1 b1 a (X * b) * ((a1 : Int) ^ i * ((X : Int) * b1) ^ j)))) := fun i j => (S_mul2 _ _ _ _).symm
  simp only [h1]
  rw [S_swap4]
  apply S_ext; intro a1
  apply S_ext; intro b1
  have h2 : ∀ i j : Nat, c i j * (K.J a1 b1 a b * ((((a1 : Int) - a) * ((X : Int) * b1 - X * b)) * (fam p d L a1 b1 a (X * b) * ((a1 : Int) ^ i * ((X : Int) * b1) ^ j))))
      = (K.J a1 b1 a b * ((((a1 : Int) - a) * ((X : Int) * b1 - X * b)) * fam p d L a1 b1 a (X * b))) * ((c i j * ((X : Int) * b1) ^ j) * (a1 : Int) ^ i) := fun i j => by grind
  simp only [h2, S_mul2]
  unfold pv
  rw [S_ext fun i => S_mul_right ((a1 : Int) ^ i) (fun j => c i j * ((X : Int) * b1) ^ j) (d + 1)]
  grind
/-- If the form with all monomials vanishes, then the family lies in the radical. -/
theorem dual_zero {K : Circ m n} {L : Nat → Nat → Nat → Nat → Int} (h : ∀ a b i j, a < m → b < n → i < p → j < d + 1 → dual K p d X L a b i j = 0) : Rad K p d X (fam p d L) := by
  intro f hf a b ha hb
  obtain ⟨c, hc⟩ := hf.coef
  rw [← S_zero2 (F := fun i j => c i j * dual K p d X L a b i j) (m := p) (n := d + 1) fun i j hi hj => by rw [h a b i j ha hb hi hj]; simp, dual_pair]
  simp only [hc]
/-- the form of two families -/
def form (K : Circ m n) (X : Nat) (u w : Nat → Nat → Int → Int → Int) : Int :=
  S m fun a => S n fun b => S m fun a1 => S n fun b1 => K.J a1 b1 a b * ((((a1 : Int) - a) * ((X : Int) * b1 - X * b)) * (u a1 b1 a (X * b) * w a b a1 (X * b1)))
theorem form_dual (K : Circ m n) (L W : Nat → Nat → Nat → Nat → Int) :
    S m (fun a => S n fun b => S p fun i => S (d + 1) fun j => W a b i j * dual K p d X L a b i j) = form K X (fam p d L) (fam p d W) :=
  S_ext (fun a => S_ext (fun b => dual_pair K L a b (W a b)) n) m
/-- The form vanishes if the second family satisfies the moment conditions. -/
theorem form_moments (K : Circ m n) {u w : Nat → Nat → Int → Int → Int} (hu : Fpoly m n p d u) (hw : ZZ m n p d X w) : form K X u w = 0 := by
  unfold form
  rw [S_swap4]
  apply S_zero2; intro a1 b1 ha1 hb1
  have hF := hu a1 b1 ha1 hb1
  have h1 := hw.cycle K a1 b1 (F := fun y v => (a1 - y) * ((v - X * b1) * u a1 b1 y v)) (fun y => ((hF.right y).lin _).smul _) (fun v => ((hF.left v).smul _).lin' _) a1 (X * b1)
  rw [← h1]
  apply S_ext; intro a
  apply S_ext; intro b
  rw [K.J_symm a b a1 b1]; grind
/-- The form vanishes if at every crossing one of the two values is zero. -/
theorem form_cross (K : Circ m n) {u w : Nat → Nat → Int → Int → Int}
    (h : ∀ a b a1 b1, a < m → b < n → a1 < m → b1 < n → a1 ≠ a → b1 ≠ b → K.J a1 b1 a b ≠ 0 → u a1 b1 a (X * b) * w a b a1 (X * b1) = 0) : form K X u w = 0 := by
  apply S_zero2; intro a b ha hb
  apply S_zero2; intro a1 b1 ha1 hb1
  by_cases e1 : a1 = a
  · subst e1; simp
  · by_cases e2 : b1 = b
    · subst e2; simp
    · by_cases e3 : K.J a1 b1 a b = 0
      · rw [e3]; simp
      · rw [h a b a1 b1 ha hb ha1 hb1 e1 e2 e3]; simp

/-! ### Moment conditions with powers -/
theorem of_powers {N D : Nat} {μ c : Nat → Int} (h : ∀ e, e < D → S N (fun i => μ i ^ e * c i) = 0) {f : Int → Int} (hf : P1 D f) : S N (fun i => f (μ i) * c i) = 0 := by
  obtain ⟨k, hk⟩ := hf.coef
  have h1 : S N (fun i => f (μ i) * c i) = S D fun e => k e * S N fun i => μ i ^ e * c i := by
    simp only [hk, ← S_mul]
    rw [S_comm]
    apply S_ext; intro i
    rw [← S_mul_right]
    exact S_ext (fun e => Int.mul_assoc ..) D
  rw [h1]
  exact S_eq_zero fun e he => by rw [h e he]; simp
/-- The conditions for the first `d + 2` b-vertices follow from the other ones. -/
theorem ZZ_of_powers (hX : 1 ≤ X) {W : Nat → Nat → Nat → Nat → Int}
    (h1 : ∀ i j, i < p → j < d + 1 → ∀ a e, a < m → e < d + 2 → S n (fun b => ((X : Int) * b) ^ e * W a b i j) = 0)
    (h2 : ∀ i j, i < p → j < d + 1 → ∀ b e, b < n → d + 2 ≤ b → e < p + 1 → S m (fun a => (a : Int) ^ e * W a b i j) = 0) : ZZ m n p d X (fam p d W) := by
  have hX' : (X : Int) ≠ 0 := by omega
  -- the remaining conditions
  have h3 : ∀ i j, i < p → j < d + 1 → ∀ b e, b < n → e < p + 1 → S m (fun a => (a : Int) ^ e * W a b i j) = 0 := by
    intro i j hi hj b e hb he
    by_cases hb' : d + 2 ≤ b
    · exact h2 i j hi hj b e hb hb' he
    have h4 : ∀ c, c < d + 2 → S n (fun b => ((X : Int) * b) ^ c * S m fun a => (a : Int) ^ e * W a b i j) = 0 := by
      intro c hc
      simp only [← S_mul]
      rw [S_comm]
      apply S_eq_zero; intro a ha
      rw [S_ext (G := fun b => (a : Int) ^ e * (((X : Int) * b) ^ c * W a b i j)) fun b => by grind, S_mul, h1 i j hi hj a c ha hc]; simp
    have hF := lp_poly (fun i => (X : Int) * ((b + (1 + i)) % (d + 2) : Nat)) (d + 1)
    have h5 := of_powers (μ := fun b => (X : Int) * b) h4 hF
    rw [S_single_eq hb fun b' hb1 hne => ?_] at h5
    · refine (Int.mul_eq_zero.1 h5).resolve_left (lp_ne fun i hi e => ?_)
      have e1 := Int.ofNat_inj.1 (Int.eq_of_mul_eq_mul_left hX' e)
      have := mod_inj (k := b) (i := 0) (j := 1 + i) (m := d + 2) (by rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; exact e1) (by omega) (by omega)
      omega
    · by_cases h6 : d + 2 ≤ b'
      · rw [h2 i j hi hj b' e hb1 h6 he]; simp
      · -- one of the zeros
        have h7 : ∃ k, k < d + 1 ∧ (b + (1 + k)) % (d + 2) = b' := by
          by_cases h8 : b < b'
          · exact ⟨b' - b - 1, by omega, by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
          · refine ⟨b' + (d + 2) - b - 1, by omega, ?_⟩
            rw [show b + (1 + (b' + (d + 2) - b - 1)) = b' + (d + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        obtain ⟨k, hk, h8⟩ := h7
        have := lp_zero (z := fun i => (X : Int) * ((b + (1 + i)) % (d + 2) : Nat)) hk
        rw [h8] at this
        rw [this]; simp
  refine ⟨fun a b _ _ => pv_poly _ _ _, fun a ha f hf y v => ?_, fun b hb f hf y v => ?_⟩
  · show S n (fun b => f (X * b) * pv p (d + 1) (W a b) y v) = 0
    rw [← pv_sum p (d + 1) (fun b => f (X * b)) (fun b => W a b)]
    exact pv_zero (fun i j hi hj => of_powers (μ := fun b => (X : Int) * b) (fun e he => h1 i j hi hj a e ha he) hf) y v
  · show S m (fun a => f a * pv p (d + 1) (W a b) y v) = 0
    rw [← pv_sum p (d + 1) (fun a => f a) (fun a => W a b)]
    exact pv_zero (fun i j hi hj => of_powers (μ := fun a => (a : Int)) (fun e he => h3 i j hi hj b e hb he) hf) y v
end BookCrossing.Order
