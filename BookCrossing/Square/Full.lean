import BookCrossing.Square.Table
/-!
# The lower bound if two vertices are missing in one group of the first part, for `n` up to `7 m² / 8`

`Cor.full`: no drawing is better than the formula `Ratio.wide` with `i ≤ 2`, for all sizes of the groups of the second part.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

/-- the numbers of special edges are at most `√(0.67 b)` -/
theorem spec_wide {a b k δ : Int} (ha : 1 ≤ a) (hk : 0 ≤ k) (h : 2 * (a * k) ≤ b + δ) (hδ : 1000 * δ ≤ b) (hb : 0 ≤ b) (h7 : 8 * b ≤ 21 * (a * a)) : 100 * (k * k) ≤ 67 * b := by
  refine Int.le_of_mul_le_mul_left (a := a * a) ?_ (Int.mul_pos (by omega) (by omega))
  have p0 := Int.mul_nonneg (by omega : 0 ≤ a) hk
  have p := Int.mul_le_mul (by omega : 2000 * (a * k) ≤ 1001 * b) (by omega : 2000 * (a * k) ≤ 1001 * b) (by omega) (by omega)
  have q := Int.mul_le_mul_of_nonneg_right h7 hb
  have e1 : 2000 * (a * k) * (2000 * (a * k)) = 4000000 * (a * a * (k * k)) := by grind
  have e2 : 1001 * b * (1001 * b) = 1002001 * (b * b) := by grind
  have e3 : 21 * (a * a) * b = 21 * (a * a * b) := Int.mul_assoc _ _ _
  have e4 : 8 * b * b = 8 * (b * b) := Int.mul_assoc _ _ _
  have e5 : a * a * (100 * (k * k)) = 100 * (a * a * (k * k)) := Int.mul_left_comm _ _ _
  have e6 : a * a * (67 * b) = 67 * (a * a * b) := Int.mul_left_comm _ _ _
  have bb := mul_self_nonneg b
  rw [e1, e2] at p
  rw [e3, e4] at q
  rw [e5, e6]
  omega
/-- the numbers of special edges are at most `2 a` -/
theorem spec_a {a b k : Int} (ha : 1 ≤ a) (kb : 100 * (k * k) ≤ 67 * b) (h7 : 8 * b ≤ 21 * (a * a)) : k ≤ 2 * a := by
  refine Int.not_lt.1 fun g => ?_
  have := Int.mul_le_mul (Int.le_of_lt g) (Int.le_of_lt g) (by omega) (by omega)
  have e2 : 2 * a * (2 * a) = 4 * (a * a) := by grind
  have := Int.mul_pos (by omega : 0 < a) (by omega : 0 < a)
  omega

/-- the numbers `i`, `k`, `l` in the formula: `k, l ≤ m / 2`, and `k, l ≤ m / 3` for `i = 0` -/
def Rng (m i k l : Nat) : Prop := i ≤ 2 ∧ (i = 0 → k ≤ m / 3 ∧ l ≤ m / 3) ∧ k ≤ m / 2 ∧ l ≤ m / 2
/-- the numbers `G` and `Q` can be chosen with `Q ≠ 0` if `b` is large -/
theorem tgt_shift {d G Q N g H b Y : Int} (h : Tgt d G Q) (h2 : 0 ≤ Y) (big : 4 * Y ≤ 3 * b) (key : Y * (900 + N + g) ≤ 8000 * (b * (G - g)) + 1000 * ((4 * N - 16 * Q) * Y) - 2680 * (H * b)) :
    ∃ G' Q' : Int, Tgt d G' Q' ∧ Q' ≠ 0 ∧ Y * (900 + N + g) ≤ 8000 * (b * (G' - g)) + 1000 * ((4 * N - 16 * Q') * Y) - 2680 * (H * b) := by
  by_cases f : Q = 0
  · subst f
    have key2 : ∀ Q' : Int, Q' ≤ 2 → Y * (900 + N + g) ≤ 8000 * (b * (G + 3 - g)) + 1000 * ((4 * N - 16 * Q') * Y) - 2680 * (H * b) := fun Q' h1 => by
      have k1 := Int.mul_nonneg (by omega : 0 ≤ 2 - Q') h2
      have e1 : b * (G + 3 - g) = b * (G - g) + 3 * b := by grind
      have e2 : (4 * N - 16 * Q') * Y = (4 * N - 16 * 0) * Y - 32 * Y + 16 * ((2 - Q') * Y) := by grind
      rw [e1, e2]; omega
    unfold Tgt at h ⊢
    rcases (by omega : (d = 0 ∧ G = 0) ∨ (d = 1 ∧ G = 2) ∨ (d = 2 ∧ G = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨3, 1, by omega, by decide, key2 1 (by decide)⟩
    · exact ⟨5, 2, by omega, by decide, key2 2 (by decide)⟩
    · exact ⟨4, 1, by omega, by decide, key2 1 (by decide)⟩
  · exact ⟨G, Q, h, f, key⟩

/-- the best number `q` of special edges at both corners, if the drawing is better than the formula -/
theorem far_target {m n a b : Nat} {d G Q N g H C T : Int} (hm : m + 2 = 3 * a) (hd : (n : Int) + d = 3 * b) (ha : 100 ≤ a) (hb : 5 ≤ b) (r2 : 8 * (b : Int) ≤ 21 * (a * a)) (h : Tgt d G Q)
    (key : (a : Int) * a * (900 + N + g) ≤ 8000 * (b * (G - g)) + 1000 * ((4 * N - 16 * Q) * ((a : Int) * a)) - 2680 * (H * b)) (B : ∀ i k l : Nat, Rng m i k l → 4 * C + 4 * wide m n i k l < T) :
    ∃ (q : Nat) (G Q W : Int), 0 ≤ G ∧ G ≤ 8 ∧ 2 * ((a : Int) * q) ≤ b ∧ (b : Int) ≤ 2 * (a * q) + 2 * a ∧ (a : Int) * a * (900 + N + g) ≤ 8000 * (b * (G - g)) + 1000 * ((4 * N - 16 * Q) * ((a : Int) * a)) - 2680 * (H * b) ∧
      4 * C + W < T ∧ 8 * ((q : Int) * b) - 8 * ((a - 1) * ((q : Int) * q)) + 4 * (G * ((a - 1) * (q : Int))) - 3 * ((q : Int) * q) - 32 * q - 4 - 4 * (Q * ((a : Int) * a)) ≤ W := by
  have g0 := Nat.div_add_mod b (2 * a)
  have g2 := Nat.mod_lt b (by omega : 2 * a > 0)
  generalize b / (2 * a) = q at g0
  have g4 : ((2 * a * q : Nat) : Int) = 2 * (a * q) := by push_cast; exact Int.mul_assoc _ _ _
  obtain ⟨G, Q, ht, key, q3⟩ : ∃ G' Q' : Int, Tgt d G' Q' ∧ (a : Int) * a * (900 + N + g) ≤ 8000 * (b * (G' - g)) + 1000 * ((4 * N - 16 * Q') * ((a : Int) * a)) - 2680 * (H * b) ∧ (Q' = 0 → q ≤ m / 3) := by
    by_cases f : q ≤ m / 3
    · exact ⟨G, Q, h, key, fun _ => f⟩
    · have big : 4 * ((a : Int) * a) ≤ 3 * b := by
        have k1 := Int.mul_le_mul_of_nonneg_left (by omega : (a : Int) ≤ q) (by omega : 0 ≤ (a : Int))
        omega
      obtain ⟨G', Q', t1, t2, t3⟩ := tgt_shift h (mul_self_nonneg (a : Int)) big key
      exact ⟨G', Q', t1, t3, fun e => absurd e t2⟩
  obtain ⟨i, hi, i0, tg⟩ := wide_target (n := n) (b := b) hm hd hb ht
  have q2 : q ≤ m / 2 := by
    have : 16 * (q : Int) ≤ 21 * a := by
      refine Int.le_of_mul_le_mul_left (a := (a : Int)) ?_ (by omega)
      have e1 : (a : Int) * (16 * q) = 16 * (a * q) := Int.mul_left_comm _ _ _
      have e2 : (a : Int) * (21 * a) = 21 * (a * a) := Int.mul_left_comm _ _ _
      omega
    omega
  exact ⟨q, G, Q, _, by unfold Tgt at ht; omega, by unfold Tgt at ht; omega, by omega, by omega, key, B i q q ⟨hi, fun e => ⟨q3 (i0 e), q3 (i0 e)⟩, q2, q2⟩, tg q⟩
/-- a drawing that is better than the formula is better in the coarse form -/
theorem btr_of_wide {m n a b : Nat} {C T : Int} (hm : m + 2 = 3 * a) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (ha : 100 ≤ a) (hb : 5 ≤ b) (r2 : 8 * (b : Int) ≤ 21 * (a * a)) (B : ∀ i k l : Nat, Rng m i k l → 4 * C + 4 * wide m n i k l < T) : Btr a b C T := fun q hq => by
  have q2 : 16 * (q : Int) ≤ 21 * a := by
    refine Int.le_of_mul_le_mul_left (a := (a : Int)) ?_ (by omega)
    have e1 : (a : Int) * (16 * q) = 16 * (a * q) := Int.mul_left_comm _ _ _
    have e2 : (a : Int) * (21 * a) = 21 * (a * a) := Int.mul_left_comm _ _ _
    omega
  by_cases f : q ≤ m / 3
  · have h1 := B 0 q q ⟨by decide, fun _ => ⟨f, f⟩, by omega, by omega⟩
    rw [wide_zero m n q q (by omega)] at h1
    have h2 := w_any hm hn hn2 q q
    omega
  · have k : ∀ G Q : Int, Tgt (3 * (b : Int) - n) G Q → Q ≠ 0 → 3 ≤ G → Q ≤ 2 → 4 * C + 4 * (((b : Int) - a) * (q + q) - (a - 1) * (q * q - q + q * q - q) - q * q) < T := fun G Q h1 h2 h3 h4 => by
      obtain ⟨i, hi, i0, tg⟩ := wide_target (n := n) (b := b) hm (by omega) hb h1
      have h5 := B i q q ⟨hi, fun e => absurd (i0 e) h2, by omega, by omega⟩
      have h6 := tg q
      have aq : ((a : Int) - 1) * a ≤ (a - 1) * q := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have k1 := Int.mul_nonneg (by omega : 0 ≤ G - 3) (Int.le_trans (Int.mul_nonneg (by omega : (0 : Int) ≤ a - 1) (by omega : (0 : Int) ≤ a)) aq)
      have k2 := Int.mul_nonneg (by omega : 0 ≤ 2 - Q) (mul_self_nonneg (a : Int))
      have k3 := Int.mul_le_mul_of_nonneg_right (by omega : (100 : Int) ≤ a) (by omega : (0 : Int) ≤ a)
      have e1 : ((b : Int) - a) * (q + q) - (a - 1) * (q * q - q + q * q - q) - q * q = 2 * ((q : Int) * b) - 2 * ((a - 1) * ((q : Int) * q)) - 2 * q - q * q := by grind
      have e2 : (G - 3) * ((a - 1) * (q : Int)) = G * ((a - 1) * (q : Int)) - 3 * ((a - 1) * (q : Int)) := by grind
      have e3 : (2 - Q) * ((a : Int) * a) = 2 * ((a : Int) * a) - Q * ((a : Int) * a) := by grind
      have e4 : ((a : Int) - 1) * a = a * a - a := by grind
      have qq := mul_self_nonneg (q : Int)
      rw [e1]
      omega
    rcases (by omega : 3 * (b : Int) - n = 0 ∨ 3 * (b : Int) - n = 1 ∨ 3 * (b : Int) - n = 2) with e | e | e
    · exact k 3 1 (by unfold Tgt; omega) (by decide) (by decide) (by decide)
    · exact k 5 2 (by unfold Tgt; omega) (by decide) (by decide) (by decide)
    · exact k 4 1 (by unfold Tgt; omega) (by decide) (by decide) (by decide)

section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int} {p s : Fin m}
/-- **Sizes with a margin** -/
theorem Cor.far_false (h : Cor R L a b D sb sa c μ τ β p s) {x k l δ G Q : Int} (T : Thin x R a b (gb sb)) (hx : 100000 ≤ x) (ha : 100 * x ≤ a) (hL : 2 * x ≤ L) (r2 : 8 * (b : Int) ≤ 21 * (a * a))
    (hk : k = ct (OS D sb sa p)) (hl : l = ct (OS (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s)) (d0 : 0 ≤ δ) (d1 : x * δ ≤ b) (g1 : 2 * (a * k) ≤ b + δ) (g3 : 2 * (a * l) ≤ b + δ)
    (kb : 100 * (k * k) ≤ 67 * b) (lb : 100 * (l * l) ≤ 67 * b) (hS : 5 * (x * SP D sb sa a b c) < a * b) (ht : Tgt (3 * (b : Int) - n) G Q)
    (key : (a : Int) * a * (900 + (2 * vq μ τ β + bm β) + (pos (β - τ) + pos (β - μ))) ≤ 8000 * (b * (G - (pos (β - τ) + pos (β - μ)))) + 1000 * ((4 * (2 * vq μ τ β + bm β) - 16 * Q) * ((a : Int) * a)) - 2680 * (flat μ τ β * b))
    (B : ∀ i k l : Nat, Rng m i k l → 4 * (crossings D : Int) + 4 * wide m n i k l < tri a (3 * a - m) * tri b (3 * b - n)) : False := by
  have z := h.drw.reg.sizes
  have r3 := h.drw.reg.r3
  have r5 := h.drw.reg.r5
  have hm := h.drw.hm
  have hn := h.drw.hn
  obtain ⟨q, G, Q, w1, G1, G2, g0, g2, key, B1, tg⟩ := far_target (n := n) (b := b) hm (by omega) (by omega) (by omega) r2 ht key B
  obtain ⟨k0, l0, _⟩ := h.kl
  rw [← hk] at k0
  rw [← hl] at l0
  obtain ⟨K, hK⟩ : ∃ K : Nat, (K : Int) = k := ⟨_, Int.toNat_of_nonneg k0⟩
  obtain ⟨K', hK'⟩ : ∃ K' : Nat, (K' : Int) = l := ⟨_, Int.toNat_of_nonneg l0⟩
  obtain ⟨e, he⟩ : ∃ e : Nat, (e : Int) = pos (β - τ) := ⟨_, Int.toNat_of_nonneg (pos_nonneg _)⟩
  obtain ⟨e', he'⟩ : ∃ e' : Nat, (e' : Int) = pos (β - μ) := ⟨_, Int.toNat_of_nonneg (pos_nonneg _)⟩
  obtain ⟨P, E, P0, hP, _, E1, _, M⟩ := h.master hk hl kb lb (by omega) ha hL hS hK hK' he he'
  -- the formula
  have quad := quad_num (a := a) (b := b) (k := k) (l := l) (q := q) (by omega) (by omega) (by omega)
  -- the larger one of the two numbers
  have xδ : 100000 * δ ≤ b := Int.le_trans (Int.mul_le_mul_of_nonneg_right hx d0) d1
  obtain ⟨W, W0, W1, W2, W3, W4, W5⟩ := max_spec (e := e) (e' := e') hK hK' k0 l0 g1 g3 kb lb
  have near := near_sq (a := a) (b := b) (M := W) (k0 := q) (δ := δ) (by omega) W0 d0 (by omega) (by omega) r5 W1 (by omega)
  have hmx : 4 * ((max (kappa e K) (kappa e' K') : Nat) : Int) ≤ W * W + flat μ τ β * (W * W) := by
    unfold flat
    by_cases g : τ < β ∧ μ < β
    · have := W4 (one_pos he g.1) (one_pos he' g.2)
      rw [ite_eq_left g, Int.zero_mul]; omega
    · rw [ite_eq_right g, Int.one_mul]; omega
  have fl : flat μ τ β = 0 ∨ flat μ τ β = 1 := by
    unfold flat
    by_cases g : τ < β ∧ μ < β
    · exact Or.inl (ite_eq_left g)
    · exact Or.inr (ite_eq_right g)
  -- the small terms
  obtain ⟨H, H1, H2, H3, H4⟩ := T.t4
  have cr := h.corr_H H1 H2 H4
  have aH := Int.mul_nonneg (by omega : 0 ≤ (a : Int)) (by omega : 0 ≤ H)
  have xH : x * (a * H) ≤ b := by
    have x1 := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ x) (by omega : 0 ≤ x)
    have p1 := Int.mul_le_mul_of_nonneg_right (by omega : x ≤ 4000000 * (x * x)) aH
    omega
  have xc := Int.le_trans (Int.mul_le_mul_of_nonneg_left cr (by omega : 0 ≤ x)) xH
  have dβ := H2 _ (pl_lt c 2)
  rw [h.u2] at dβ
  have hN : 0 ≤ 2 * vq μ τ β + bm β := by have := vq_nonneg μ τ β; have := bm_nonneg β; omega
  have qa : (q : Int) ≤ 2 * a := by
    refine Int.le_of_mul_le_mul_left (a := (a : Int)) ?_ (by omega)
    have e1 : (a : Int) * (2 * a) = 2 * (a * a) := Int.mul_left_comm _ _ _
    have := mul_self_nonneg (a : Int)
    omega
  exact other_sizes_num (N := 2 * vq μ τ β + bm β) (H := flat μ τ β) (Z := W * W) (J := H) (x := x) k0 l0 (by omega : (0 : Int) ≤ q) (pos_nonneg _) (pos_nonneg _) ⟨G1, G2⟩ hN hx (by omega) d0 fl M B1 tg quad.1 g1 g3 (by omega) near W2 hmx W5 hP key r2 E1
    (spec_a (by omega) kb r2) (spec_a (by omega) lb r2) qa d1 xc (by omega) (by omega) xH
/-- the correction term for the best sizes -/
theorem best_corr {d μ τ β : Int} (h : Best d μ τ β) (hd : μ + τ + β = d) : τ ≤ β ∧ μ ≤ β ∧ 0 ≤ vq μ τ β ∧ vq μ τ β ≤ 10 ∧ 2 * (μ * μ + τ * τ + β * β - d) = 2 * vq μ τ β := by
  have g : τ ≤ β ∧ μ ≤ β := by unfold Best at h; omega
  refine ⟨g.1, g.2, vq_nonneg _ _ _, ?_, ?_⟩
  · unfold Best at h
    rcases h with ⟨_, h | h | h | h⟩ | ⟨_, h | h | h | h⟩ | ⟨_, h | h | h | h | h⟩ <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> decide
  · unfold vq
    rw [ite_eq_left g, ← hd]
    grind
/-- two groups of the same size at a corner -/
theorem best_flat {d μ τ β : Int} (h : Best d μ τ β) (f : τ = β ∨ μ = β) : vq μ τ β = 0 := by
  unfold Best at h
  rcases h with ⟨_, h | h | h | h⟩ | ⟨_, h | h | h | h⟩ | ⟨_, h | h | h | h | h⟩ <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> first | rfl | (exfalso; omega)
/-- the numbers of special edges are at most `m / 2` -/
theorem spec_half {m a b : Nat} {k δ : Int} (hm : m + 2 = 3 * a) (ha : 100 ≤ a) (h : 2 * ((a : Int) * k) ≤ b + δ) (hδ : 1000 * δ ≤ b) (r2 : 8 * (b : Int) ≤ 21 * (a * a)) : k ≤ (m / 2 : Nat) := by
  have q2 : 100 * k ≤ 135 * a := by
    refine Int.le_of_mul_le_mul_left (a := (a : Int)) ?_ (by omega)
    have e1 : (a : Int) * (100 * k) = 100 * (a * k) := Int.mul_left_comm _ _ _
    have e2 : (a : Int) * (135 * a) = 135 * (a * a) := Int.mul_left_comm _ _ _
    have := mul_self_nonneg (a : Int)
    omega
  omega
/-- the numbers for the best sizes -/
theorem best_num {T C W a b k l β u u' M V cr : Int} (m : T + 4 * ((a - 1) * (k * k + l * l)) - 4 * ((k + l) * b) - 4 * ((a - 1) * (k * u + l * u')) + 4 * ((k + l) * β) + 4 * (k * l) + 2 * (V * (a * (a - 1))) ≤ 4 * C + cr + 4 * M) (hcr : cr = 2 * V)
    (w : 4 * W = 4 * ((k + l) * b) - 4 * ((k + l) * β) - 4 * ((a - 1) * (k * k + l * l)) + 4 * ((a - 1) * (k * u + l * u')) - 4 * (k * l) + 4 * M - 2 * (V * (a * a - a - 1))) : T ≤ 4 * C + 4 * W := by
  have e1 : V * (a * (a - 1)) = V * (a * a) - V * a := by grind
  have e2 : V * (a * a - a - 1) = V * (a * a) - V * a - V := by grind
  omega
/-- **The lower bound** for `a² / 2 ≤ b ≤ 21 a² / 8` -/
theorem Cor.full (h : Cor R L a b D sb sa c μ τ β p s) {x : Int} (T : Thin x R a b (gb sb)) (hx : 100000 ≤ x) (ha : 100 * x ≤ a) (hL : 2 * x ≤ L) (r1 : (a : Int) * a ≤ 2 * b) (r2 : 8 * (b : Int) ≤ 21 * (a * a)) :
    ∃ i k l : Nat, Rng m i k l ∧ tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (crossings D : Int) + 4 * wide m n i k l := by
  by_cases B : ∃ i k l : Nat, Rng m i k l ∧ tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (crossings D : Int) + 4 * wide m n i k l
  · exact B
  exfalso
  have B : ∀ i k l : Nat, Rng m i k l → 4 * (crossings D : Int) + 4 * wide m n i k l < tri a (3 * a - m) * tri b (3 * b - n) := fun i k l hi => Int.not_le.1 fun g => B ⟨i, k, l, hi, g⟩
  have z := h.drw.reg.sizes
  have r3 := h.drw.reg.r3
  have r5 := h.drw.reg.r5
  have hm := h.drw.hm
  have hn := h.drw.hn
  have hn2 := h.drw.hn2
  have B0 := btr_of_wide hm hn hn2 (by omega) (by omega) r2 B
  -- the numbers of special edges
  obtain ⟨k, hk⟩ : ∃ k, k = ct (OS D sb sa p) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = ct (OS (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s) := ⟨_, rfl⟩
  obtain ⟨k0, l0, _⟩ := h.kl
  rw [← hk] at k0
  rw [← hl] at l0
  obtain ⟨f1, _, f3, _, f5⟩ := h.first (by omega) T hk hl B0
  obtain ⟨δ, d0, d1, up⟩ := part_num (b := b) (by omega : 1 ≤ x) (by omega)
  have g1 := up _ f1
  have g3 := up _ f3
  have hδ : 1000 * δ ≤ b := Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega : 1000 ≤ x) d0) d1
  have kb := spec_wide (a := a) (b := b) (k := k) (δ := δ) (by omega) k0 (by omega) hδ (by omega) r2
  have lb := spec_wide (a := a) (b := b) (k := l) (δ := δ) (by omega) l0 (by omega) hδ (by omega) r2
  have hS := surplus_small (a := a) (b := b) (by omega : 1000 ≤ x) (by omega) (by omega) r5 SP_nonneg f5
  have fin := fun G Q : Int => h.far_false (G := G) (Q := Q) T hx ha hL r2 hk hl d0 d1 (by omega) (by omega) kb lb hS
  have sm := h.sum
  have d2 : 0 ≤ 3 * (b : Int) - n ∧ 3 * (b : Int) - n ≤ 2 := by omega
  rcases sizes_far sm d2 with s | ⟨G, Q, s1, s2⟩
  · obtain ⟨v1, v2, v3, v4, v5⟩ := best_corr s sm
    by_cases E0 : vq μ τ β = 0 → 10 * k ≤ 9 * a ∧ 10 * l ≤ 9 * a
    · -- the drawing is one of the drawings of the formula
      obtain ⟨K, hK⟩ : ∃ K : Nat, (K : Int) = k := ⟨_, Int.toNat_of_nonneg k0⟩
      obtain ⟨K', hK'⟩ : ∃ K' : Nat, (K' : Int) = l := ⟨_, Int.toNat_of_nonneg l0⟩
      obtain ⟨e, he⟩ : ∃ e : Nat, (e : Int) = pos (β - τ) := ⟨_, Int.toNat_of_nonneg (pos_nonneg _)⟩
      obtain ⟨e', he'⟩ : ∃ e' : Nat, (e' : Int) = pos (β - μ) := ⟨_, Int.toNat_of_nonneg (pos_nonneg _)⟩
      have va := Int.mul_le_mul_of_nonneg_right v4 (by omega : 0 ≤ (a : Int))
      have M := h.master_sharp hk hl kb lb (by omega : 100 ≤ x) hL hS (by omega) hK hK' he he' (fun f => (E0 (best_flat s (Or.inl f))).1) fun f => (E0 (best_flat s (Or.inr f))).2
      obtain ⟨i, k', l', hi, i0, kl, w⟩ := wide_best (n := n) (b := b) (K := K) (K' := K') hm (by omega) (by omega) s he he'
      rw [hK, hK'] at w
      have := best_num M (h.corr_eq.trans v5) w
      have k2 := spec_half hm (by omega) (by omega : 2 * (a * k) ≤ b + δ) hδ r2
      have l2 := spec_half hm (by omega) (by omega : 2 * (a * l) ≤ b + δ) hδ r2
      have := B i k' l' ⟨hi, fun f => by have := E0 (i0 f); omega, by omega, by omega⟩
      omega
    · -- there are too many special edges for groups of almost the same size
      have E0 := Classical.not_imp.1 E0
      have big : 16 * ((a : Int) * a) ≤ 10 * b := by
        have q1 : ∀ k : Int, 9 * a < 10 * k → 2 * (a * k) ≤ b + δ → 16 * ((a : Int) * a) ≤ 10 * b := fun k g g' => by
          have := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt g) (by omega : 0 ≤ (a : Int))
          have e1 : (a : Int) * (9 * a) = 9 * (a * a) := Int.mul_left_comm _ _ _
          have e2 : (a : Int) * (10 * k) = 10 * (a * k) := Int.mul_left_comm _ _ _
          omega
        rcases (by omega : 9 * a < 10 * k ∨ 9 * a < 10 * l) with g | g
        · exact q1 k g (by omega)
        · exact q1 l g (by omega)
      have Y0 := mul_self_nonneg (a : Int)
      have E1 := E0.1
      unfold Best at s
      rcases s with ⟨e0, h | h | h | h⟩ | ⟨e0, h | h | h | h⟩ | ⟨e0, h | h | h | h | h⟩ <;> obtain ⟨rfl, rfl, rfl⟩ := h
      · exact fin 6 3 (by unfold Tgt; omega) (by
          rw [show vq 0 0 0 = 0 from rfl, show bm 0 = 0 from rfl, show pos (0 - 0) = 0 from rfl, show flat 0 0 0 = 1 from rfl]; omega) B
      · exact absurd E1 (by decide)
      · exact absurd E1 (by decide)
      · exact absurd E1 (by decide)
      · exact fin 5 2 (by unfold Tgt; omega) (by
          rw [show vq 0 0 1 = 0 from rfl, show bm 1 = 0 from rfl, show pos (1 - 0) = 1 from rfl, show flat 0 0 1 = 0 from rfl]; omega) B
      · exact absurd E1 (by decide)
      · exact absurd E1 (by decide)
      · exact absurd E1 (by decide)
      · exact fin 7 4 (by unfold Tgt; omega) (by
          rw [show vq 0 1 1 = 0 from rfl, show bm 1 = 0 from rfl, show pos (1 - 1) = 0 from rfl, show pos (1 - 0) = 1 from rfl, show flat 0 1 1 = 1 from rfl]; omega) B
      · exact fin 7 4 (by unfold Tgt; omega) (by
          rw [show vq 1 0 1 = 0 from rfl, show bm 1 = 0 from rfl, show pos (1 - 1) = 0 from rfl, show pos (1 - 0) = 1 from rfl, show flat 1 0 1 = 1 from rfl]; omega) B
      · exact absurd E1 (by decide)
      · exact absurd E1 (by decide)
      · exact absurd E1 (by decide)
  · exact fin G Q s1 (mix_num r1 r2 s2) B
end
end BookCrossing.Stable
