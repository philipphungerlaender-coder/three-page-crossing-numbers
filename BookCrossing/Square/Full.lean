import BookCrossing.Square.Far
import BookCrossing.Square.Numbers
import BookCrossing.Square.First
/-!
# The lower bound if two vertices are missing in one group of the first part

`Cor3.full`: no drawing is better than the formula `saving` with `i ≤ 2`, for all sizes of the groups of the second part, as long as `b / a²` is smaller than the bound `tn d / td d`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

/-- the numbers of special edges are at most `√(0.92 b)` -/
theorem spec_saving {a b k δ : Int} (ha : 1 ≤ a) (hk : 0 ≤ k) (h : 2 * (a * k) ≤ b + δ) (hδ : 1000 * δ ≤ b) (hb : 0 ≤ b) (h7 : 11 * b ≤ 40 * (a * a)) : 100 * (k * k) ≤ 92 * b := by
  refine Int.le_of_mul_le_mul_left (a := a * a) ?_ (Int.mul_pos (by omega) (by omega))
  have p0 := Int.mul_nonneg (by omega : 0 ≤ a) hk
  have p := Int.mul_le_mul (by omega : 2000 * (a * k) ≤ 1001 * b) (by omega : 2000 * (a * k) ≤ 1001 * b) (by omega) (by omega)
  have q := Int.mul_le_mul_of_nonneg_right h7 hb
  have e1 : 2000 * (a * k) * (2000 * (a * k)) = 4000000 * (a * a * (k * k)) := by grind
  have e2 : 1001 * b * (1001 * b) = 1002001 * (b * b) := by grind
  have e3 : 40 * (a * a) * b = 40 * (a * a * b) := Int.mul_assoc _ _ _
  have e4 : 11 * b * b = 11 * (b * b) := Int.mul_assoc _ _ _
  have e5 : a * a * (100 * (k * k)) = 100 * (a * a * (k * k)) := Int.mul_left_comm _ _ _
  have e6 : a * a * (92 * b) = 92 * (a * a * b) := Int.mul_left_comm _ _ _
  have bb := mul_self_nonneg b
  rw [e1, e2] at p
  rw [e3, e4] at q
  rw [e5, e6]
  omega
/-- the numbers of special edges are at most `2 a` -/
theorem spec_a {a b k : Int} (ha : 1 ≤ a) (kb : 100 * (k * k) ≤ 92 * b) (h7 : 11 * b ≤ 40 * (a * a)) : k ≤ 2 * a := by
  refine Int.not_lt.1 fun g => ?_
  have := Int.mul_le_mul (Int.le_of_lt g) (Int.le_of_lt g) (by omega) (by omega)
  have e2 : 2 * a * (2 * a) = 4 * (a * a) := by grind
  have := Int.mul_pos (by omega : 0 < a) (by omega : 0 < a)
  omega

/-- the numbers `i`, `k`, `l` in the formula: `k, l ≤ m`, and `k, l ≤ m / 3` for `i = 0` -/
def Rng (m i k l : Nat) : Prop := i ≤ 2 ∧ (i = 0 → k ≤ m / 3 ∧ l ≤ m / 3) ∧ k ≤ m ∧ l ≤ m
/-- the numbers of special edges are at most `m` -/
theorem spec_m {m a b : Nat} {k δ : Int} (hm : m + 2 = 3 * a) (ha : 100 ≤ a) (h : 2 * ((a : Int) * k) ≤ b + δ) (hδ : 1000 * δ ≤ b) (r2 : 11 * (b : Int) ≤ 40 * (a * a)) : k ≤ (m : Nat) := by
  have q2 : 100 * k ≤ 185 * a := by
    refine Int.le_of_mul_le_mul_left (a := (a : Int)) ?_ (by omega)
    have e1 : (a : Int) * (100 * k) = 100 * (a * k) := Int.mul_left_comm _ _ _
    have e2 : (a : Int) * (185 * a) = 185 * (a * a) := Int.mul_left_comm _ _ _
    have := mul_self_nonneg (a : Int)
    omega
  omega
/-- the largest one of the three bounds -/
theorem bound_max {d : Nat} {b Y : Int} (hd : d ≤ 2) (Y0 : 0 ≤ Y) (h : (td d : Int) * b ≤ tn d * Y) : 11 * b ≤ 40 * Y := by
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;> simp only [tn, td] at h <;> omega
/-- the best number `q` of special edges at both corners -/
theorem best_q {m a b : Nat} (hm : m + 2 = 3 * a) (ha : 100 ≤ a) (r2 : 11 * (b : Int) ≤ 40 * (a * a)) : ∃ q : Nat, 2 * ((a : Int) * q) ≤ b ∧ (b : Int) ≤ 2 * (a * q) + 2 * a ∧ (q ≤ m ∧ 11 * (q : Int) ≤ 20 * a) ∧ (m / 3 < q → 4 * ((a : Int) * a) ≤ 3 * b) := by
  have g0 := Nat.div_add_mod b (2 * a)
  have g2 := Nat.mod_lt b (by omega : 2 * a > 0)
  generalize b / (2 * a) = q at g0
  have g4 : ((2 * a * q : Nat) : Int) = 2 * (a * q) := by push_cast; exact Int.mul_assoc _ _ _
  have q2 : 11 * (q : Int) ≤ 20 * a := by
    refine Int.le_of_mul_le_mul_left (a := (a : Int)) ?_ (by omega)
    have e1 : (a : Int) * (11 * q) = 11 * (a * q) := Int.mul_left_comm _ _ _
    have e2 : (a : Int) * (20 * a) = 20 * (a * a) := Int.mul_left_comm _ _ _
    omega
  refine ⟨q, by omega, by omega, ⟨by omega, q2⟩, fun f => ?_⟩
  have := Int.mul_le_mul_of_nonneg_left (by omega : (a : Int) ≤ q) (by omega : 0 ≤ (a : Int))
  omega
/-- a drawing that is better than the formula is better in the coarse form -/
theorem btr_of_saving {m n a b d : Nat} {C T : Int} (hm : m + 2 = 3 * a) (hn : n + d = 3 * b) (hd : d ≤ 2) (ha : 100 ≤ a) (hb : 5 ≤ b) (r2 : 11 * (b : Int) ≤ 40 * (a * a)) (B : ∀ i k l : Nat, Rng m i k l → 4 * C + 4 * saving m n i k l < T) : Btr a b C T := fun q hq => by
  have q2 : 11 * (q : Int) ≤ 20 * a := by
    refine Int.le_of_mul_le_mul_left (a := (a : Int)) ?_ (by omega)
    have e1 : (a : Int) * (11 * q) = 11 * (a * q) := Int.mul_left_comm _ _ _
    have e2 : (a : Int) * (20 * a) = 20 * (a * a) := Int.mul_left_comm _ _ _
    omega
  have aq := Int.mul_nonneg (by omega : (0 : Int) ≤ a - 1) (by omega : (0 : Int) ≤ q)
  have e1 : ((b : Int) - a) * (q + q) - (a - 1) * (q * q - q + q * q - q) - q * q = 2 * ((q : Int) * b) - 2 * ((a - 1) * ((q : Int) * q)) - 2 * q - q * q := by grind
  rw [e1]
  by_cases f : q ≤ m / 3
  · have h1 := B 0 q q ⟨by decide, fun _ => ⟨f, f⟩, by omega, by omega⟩
    rw [saving_table hm hn hd (by decide) hb] at h1
    have h2 : (short d 0 : Int) ≤ 1 := by unfold short; split <;> omega
    have h3 := Int.mul_nonneg (by omega : (0 : Int) ≤ gap2 d 0) aq
    have h4 := Int.mul_nonneg (by omega : (0 : Int) ≤ gap1 d 0) aq
    have h5 := Int.mul_nonneg (by omega : (0 : Int) ≤ q) (by omega : (0 : Int) ≤ 1 - short d 0)
    unfold form at h1
    rw [show more d 0 = 0 by unfold more; split <;> simp_all] at h1
    have e5 : ((q : Int) + q) * (b - short d 0) = 2 * (q * b) - 2 * q + 2 * (q * (1 - short d 0)) := by grind
    have e6 : ((a : Int) - 1) * (q * ((q : Int) - gap2 d 0) + q * ((q : Int) - gap1 d 0)) = 2 * ((a - 1) * ((q : Int) * q)) - gap2 d 0 * ((a - 1) * q) - gap1 d 0 * ((a - 1) * q) := by grind
    rw [e5, e6] at h1
    omega
  · have h1 := B 1 q q ⟨by decide, fun e => absurd e (by decide), by omega, by omega⟩
    have h2 := saving_low hm hn hd (by decide : 1 ≤ 2) hb q
    have k1 : ((a : Int) - 1) * a ≤ (a - 1) * q := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have k3 := Int.mul_le_mul_of_nonneg_right (by omega : (100 : Int) ≤ a) (by omega : (0 : Int) ≤ a)
    have e4 : ((a : Int) - 1) * a = a * a - a := by grind
    have qq := mul_self_nonneg (q : Int)
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;> simp only [gap2, gap1, more] at h2 <;> omega

/-! ## The best sizes -/
/-- the numbers for the best sizes -/
theorem Row.num {d i : Nat} {μ τ β : Int} (hd : d ≤ 2) (hi : i ≤ 2) (r : Row d i μ τ β) : (τ ≤ β ∧ μ ≤ β ∧ (1 ≤ i → τ < β ∧ μ < β)) ∧ vq μ τ β = 2 * more d i ∧ μ * μ + τ * τ + β * β - d = vq μ τ β ∧ vq μ τ β ≤ 10 ∧
    (i = 0 → 2 * vq μ τ β + bm β = 0 ∧ pos (β - τ) + pos (β - μ) = (gap2 d 0 + gap1 d 0 : Nat) ∧ flat μ τ β ≤ 1 ∧ (d = 1 → flat μ τ β = 0)) := by
  obtain ⟨rfl, r⟩ := r
  rcases r with ⟨r1, r2⟩ | ⟨r1, r2⟩
  · obtain rfl : τ = short d i - gap2 d i := by omega
    obtain rfl : μ = short d i - gap1 d i := by omega
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;> rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide
  · obtain rfl : τ = short d i - gap1 d i := by omega
    obtain rfl : μ = short d i - gap2 d i := by omega
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;> rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide
/-- **The formula for the best sizes** -/
theorem Row.saving {m n a b d i : Nat} {μ τ β : Int} (hm : m + 2 = 3 * a) (hn : n + d = 3 * b) (hd : d ≤ 2) (hi : i ≤ 2) (hb : 5 ≤ b) (r : Row d i μ τ β) {K K' e e' : Nat} (he : (e : Int) = β - τ) (he' : (e' : Int) = β - μ) :
    ∃ k' l' : Nat, ((k' = K ∧ l' = K') ∨ (k' = K' ∧ l' = K)) ∧ saving m n i k' l' = ((K : Int) + K') * (b - β) - (a - 1) * ((K : Int) * (K - (β - τ)) + (K' : Int) * (K' - (β - μ))) - (K : Int) * K' + (max (bonus e K) (bonus e' K') : Nat) - more d i * ((a : Int) * a - a - 1) := by
  obtain ⟨rfl, r⟩ := r
  rcases r with ⟨r1, r2⟩ | ⟨r1, r2⟩
  · obtain rfl : e = gap2 d i := by omega
    obtain rfl : e' = gap1 d i := by omega
    refine ⟨K, K', Or.inl ⟨rfl, rfl⟩, ?_⟩
    rw [saving_table hm hn hd hi hb, r1, r2]; rfl
  · obtain rfl : e = gap1 d i := by omega
    obtain rfl : e' = gap2 d i := by omega
    refine ⟨K', K, Or.inr ⟨rfl, rfl⟩, ?_⟩
    rw [saving_table hm hn hd hi hb, r1, r2, Nat.max_comm (bonus (gap1 d i) K)]
    unfold form; grind

/-- the numbers `N`, `g`, `H` for `diff` -/
def Far (d i : Nat) (μ τ β b Y : Int) : Prop := 0 ≤ diff d i (2 * vq μ τ β + bm β) (pos (β - τ) + pos (β - μ)) (flat μ τ β) b Y
section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int} {p s : Fin m}
/-- the correction term is small -/
theorem Cor3.corr_H (h : Cor3 R L a b D sb sa c μ τ β p s) {H : Int} (H1 : 1 ≤ H) (H2 : ∀ j, j < 3 → -H ≤ dev (gb sb) b j ∧ dev (gb sb) b j ≤ H) (H4 : 10000000000 * (H * H) ≤ b) :
    (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) ≤ a * H := by
  have r5 := h.r5
  have d0 := H2 _ h.hc
  have d1 := H2 _ (pl_lt c 1)
  have d2 := H2 _ (pl_lt c 2)
  rw [h.u0] at d0
  rw [h.u1] at d1
  rw [h.u2] at d2
  rw [h.corr_eq]
  have sq : ∀ y : Int, -H ≤ y → y ≤ H → y * y ≤ H * H := fun y y1 y2 => by
    have := Int.mul_nonneg (by omega : 0 ≤ H - y) (by omega : 0 ≤ H + y)
    have e : (H - y) * (H + y) = H * H - y * y := by grind
    omega
  have s1 := sq μ (by omega) (by omega)
  have s2 := sq τ (by omega) (by omega)
  have s3 := sq β (by omega) (by omega)
  have hn := h.drw.hn
  have Ha : 100 * H ≤ a := by
    refine Int.not_lt.1 fun g => ?_
    have := Int.mul_le_mul (by omega : (a : Int) ≤ 100 * H) (by omega : (a : Int) ≤ 100 * H) (by omega) (by omega)
    have e : 100 * H * (100 * H) = 10000 * (H * H) := by grind
    have := Int.mul_pos (by omega : 0 < H) (by omega : 0 < H)
    omega
  have := Int.mul_le_mul_of_nonneg_right Ha (by omega : 0 ≤ H)
  have := mul_self_nonneg H
  rw [Int.mul_assoc] at *
  omega
/-- **Sizes with a margin** -/
theorem Cor3.far_false (h : Cor3 R L a b D sb sa c μ τ β p s) {x k l δ H : Int} {d i : Nat} (H1 : 1 ≤ H) (H2 : ∀ j, j < 3 → -H ≤ dev (gb sb) b j ∧ dev (gb sb) b j ≤ H) (H4 : 10000000000 * (H * H) ≤ b) (xH : x * (a * H) ≤ b) (hx : 100000 ≤ x) (ha : 100 * x ≤ a) (hL : 2 * x ≤ L) (r2 : 11 * (b : Int) ≤ 40 * (a * a))
    (hk : k = ct (OS D sb sa p)) (hl : l = ct (OS (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s)) (d0 : 0 ≤ δ) (d1 : x * δ ≤ b) (g1 : 2 * (a * k) ≤ b + δ) (g3 : 2 * (a * l) ≤ b + δ)
    (kb : 100 * (k * k) ≤ 92 * b) (lb : 100 * (l * l) ≤ 92 * b) (hS : 5 * (x * SP D sb sa a b c) < a * b) (hd : n + d = 3 * b) (hi : i ≤ 2) (key : Far d i μ τ β b (a * a))
    (B : ∀ i k l : Nat, Rng m i k l → 4 * (crossings D : Int) + 4 * saving m n i k l < tri a (3 * a - m) * tri b (3 * b - n)) : False := by
  have z := h.drw.reg.sizes
  have r3 : 100000 * (a : Int) ≤ b := by
    have := Int.mul_le_mul_of_nonneg_left H1 (by omega : 0 ≤ (a : Int))
    have := Int.mul_le_mul hx (by omega : (a : Int) ≤ a * H) (by omega) (by omega)
    omega
  have r5 := h.r5
  have hm := h.drw.hm
  have hd2 : d ≤ 2 := by have := h.drw.hn2; omega
  -- the formula
  obtain ⟨q, q1, q2, q3, q4⟩ := best_q (b := b) hm (by omega) r2
  obtain ⟨i, hi, key, i0⟩ : ∃ i, i ≤ 2 ∧ Far d i μ τ β b (a * a) ∧ (i = 0 → q ≤ m / 3) := by
    by_cases f : i = 0 ∧ m / 3 < q
    · obtain ⟨rfl, f⟩ := f
      exact ⟨1, by decide, diff_one hd2 (mul_self_nonneg _) (q4 f) key, fun e => absurd e (by decide)⟩
    · exact ⟨i, hi, key, fun e => by omega⟩
  have B1 := B i q q ⟨hi, fun e => ⟨i0 e, i0 e⟩, q3.1, q3.1⟩
  have tg := saving_low hm hd hd2 hi (by omega) q
  have tb := table_le hd2 hi
  have quad := quad_num (a := a) (b := b) (k := k) (l := l) (q := q) (by omega) q1 q2
  -- the drawing
  obtain ⟨k0, l0, _⟩ := h.kl
  rw [← hk] at k0
  rw [← hl] at l0
  obtain ⟨K, hK⟩ : ∃ K : Nat, (K : Int) = k := ⟨_, Int.toNat_of_nonneg k0⟩
  obtain ⟨K', hK'⟩ : ∃ K' : Nat, (K' : Int) = l := ⟨_, Int.toNat_of_nonneg l0⟩
  obtain ⟨e, he⟩ : ∃ e : Nat, (e : Int) = pos (β - τ) := ⟨_, Int.toNat_of_nonneg (pos_nonneg _)⟩
  obtain ⟨e', he'⟩ : ∃ e' : Nat, (e' : Int) = pos (β - μ) := ⟨_, Int.toNat_of_nonneg (pos_nonneg _)⟩
  obtain ⟨P, E, P0, hP, _, E1, _, M⟩ := h.master hk hl kb lb (by omega) ha hL hS hK hK' he he'
  have fl : flat μ τ β = 1 ∨ flat μ τ β = 0 ∧ 1 ≤ e ∧ 1 ≤ e' := by
    unfold flat
    split
    · exact Or.inr ⟨rfl, by unfold pos at he; omega, by unfold pos at he'; omega⟩
    · exact Or.inl rfl
  -- the larger one of the two numbers
  have xδ : 100000 * δ ≤ b := Int.le_trans (Int.mul_le_mul_of_nonneg_right hx d0) d1
  obtain ⟨W, W0, W1, W2, W3, W4⟩ := max_spec hK hK' g1 g3 kb lb fl
  have near := near_sq (a := a) (b := b) (M := W) (k0 := q) (δ := δ) (by omega) W0 d0 (by omega) (by omega) r5 W1 q2
  -- the small terms
  have cr := h.corr_H H1 H2 H4
  have xc := Int.le_trans (Int.mul_le_mul_of_nonneg_left cr (by omega : 0 ≤ x)) xH
  have dβ := H2 _ (pl_lt c 2)
  rw [h.u2] at dβ
  have hN : 0 ≤ 2 * vq μ τ β + bm β := by have := vq_nonneg μ τ β; have := bm_nonneg β; omega
  exact other_sizes_num (N := 2 * vq μ τ β + bm β) (H := flat μ τ β) (Z := W * W) (J := H) (x := x) k0 l0 (by omega : (0 : Int) ≤ q) (pos_nonneg _) (pos_nonneg _) (by omega) hN hx (by omega) (by omega) d0 (by omega) M B1 tg quad.1 g1 g3 q2 near W2 W3 W4 hP key r2 E1
    (spec_a (by omega) kb r2) (spec_a (by omega) lb r2) (by omega) d1 xc (by omega) (by omega) xH
end
/-- groups of almost the same size are not the best ones for large `b` -/
theorem Row.big {d : Nat} {μ τ β b Y : Int} (hd : d ≤ 2) (r : Row d 0 μ τ β) (hY : 0 ≤ Y) (h : 16 * Y ≤ 10 * b) : Far d 1 μ τ β b Y := by
  obtain ⟨n1, n2, n3, n4⟩ := (r.num hd (by decide)).2.2.2.2 rfl
  unfold Far diff
  rw [n1, n2]
  generalize flat μ τ β = H at *
  have k := Int.mul_nonneg (by omega : 0 ≤ b) (by omega : 0 ≤ 1 - H)
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;> simp only [gap2, gap1, more] at * <;> grind
/-- the numbers for the best sizes -/
theorem best_num {T C W a b k l β u u' M V Q cr : Int} (m : T + 4 * ((a - 1) * (k * k + l * l)) - 4 * ((k + l) * b) - 4 * ((a - 1) * (k * u + l * u')) + 4 * ((k + l) * β) + 4 * (k * l) + 2 * (V * (a * (a - 1))) ≤ 4 * C + cr + 4 * M) (hcr : cr = 2 * V) (hV : V = 2 * Q)
    (w : W = (k + l) * (b - β) - (a - 1) * (k * (k - u) + l * (l - u')) - k * l + M - Q * (a * a - a - 1)) : T ≤ 4 * C + 4 * W := by
  subst hV hcr w
  grind
section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int} {p s : Fin m}
/-- **The sizes in the formula with `i = 3`** are not the best ones, as long as `b / a²` is smaller than the bound. -/
theorem Cor3.third_false (h : Cor3 R L a b D sb sa c μ τ β p s) {x k l δ H : Int} {d : Nat} (t : Third d μ τ β) (H1 : 1 ≤ H) (H2 : ∀ j, j < 3 → -H ≤ dev (gb sb) b j ∧ dev (gb sb) b j ≤ H) (H4 : 10000000000 * (H * H) ≤ b) (xH : x * (a * H) ≤ b) (hx : 100000 ≤ x) (ha : 100 * x ≤ a) (hL : 2 * x ≤ L)
    (r2 : 11 * (b : Int) ≤ 40 * (a * a)) (mar : 1000 * ((a : Int) * a) ≤ x * (tn d * (a * a) - td d * b))
    (hk : k = ct (OS D sb sa p)) (hl : l = ct (OS (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s)) (d0 : 0 ≤ δ) (d1 : x * δ ≤ b) (g1 : 2 * (a * k) ≤ b + δ) (g3 : 2 * (a * l) ≤ b + δ)
    (kb : 100 * (k * k) ≤ 92 * b) (lb : 100 * (l * l) ≤ 92 * b) (hS : 5 * (x * SP D sb sa a b c) < a * b) (hd : n + d = 3 * b)
    (B : ∀ i k l : Nat, Rng m i k l → 4 * (crossings D : Int) + 4 * saving m n i k l < tri a (3 * a - m) * tri b (3 * b - n)) : False := by
  have z := h.drw.reg.sizes
  have r3 : 100000 * (a : Int) ≤ b := by
    have := Int.mul_le_mul_of_nonneg_left H1 (by omega : 0 ≤ (a : Int))
    have := Int.mul_le_mul hx (by omega : (a : Int) ≤ a * H) (by omega) (by omega)
    omega
  have r5 := h.r5
  have hm := h.drw.hm
  have hd2 : d ≤ 2 := by have := h.drw.hn2; omega
  -- the formula
  obtain ⟨q, q1, q2, q3, _⟩ := best_q (b := b) hm (by omega) r2
  have B1 := B 2 q q ⟨by decide, fun e => absurd e (by decide), q3.1, q3.1⟩
  have tg := saving_low hm hd hd2 (by decide : 2 ≤ 2) (by omega) q
  have quad := quad_num (a := a) (b := b) (k := k) (l := l) (q := q) (by omega) q1 q2
  -- the drawing
  obtain ⟨k0, l0, _⟩ := h.kl
  rw [← hk] at k0
  rw [← hl] at l0
  obtain ⟨K, hK⟩ : ∃ K : Nat, (K : Int) = k := ⟨_, Int.toNat_of_nonneg k0⟩
  obtain ⟨K', hK'⟩ : ∃ K' : Nat, (K' : Int) = l := ⟨_, Int.toNat_of_nonneg l0⟩
  obtain ⟨e, he⟩ : ∃ e : Nat, (e : Int) = pos (β - τ) := ⟨_, Int.toNat_of_nonneg (pos_nonneg _)⟩
  obtain ⟨e', he'⟩ : ∃ e' : Nat, (e' : Int) = pos (β - μ) := ⟨_, Int.toNat_of_nonneg (pos_nonneg _)⟩
  obtain ⟨P, X, hP, hX, M⟩ := h.third t hk hl kb lb (by omega) ha hL hS hK hK' he he'
  have fl : (0 : Int) = 1 ∨ (0 : Int) = 0 ∧ 1 ≤ e ∧ 1 ≤ e' := Or.inr ⟨rfl, by unfold pos at he; unfold Third at t; omega, by unfold pos at he'; unfold Third at t; omega⟩
  -- the larger one of the two numbers
  have xδ : 100000 * δ ≤ b := Int.le_trans (Int.mul_le_mul_of_nonneg_right hx d0) d1
  obtain ⟨W, W0, W1, W2, W3, W4⟩ := max_spec hK hK' g1 g3 kb lb fl
  have near := near_sq (a := a) (b := b) (M := W) (k0 := q) (δ := δ) (by omega) W0 d0 (by omega) (by omega) r5 W1 q2
  -- the small terms
  have cr := h.corr_H H1 H2 H4
  have xc := Int.le_trans (Int.mul_le_mul_of_nonneg_left cr (by omega : 0 ≤ x)) xH
  exact third_num t (Z := W * W) (x := x) k0 l0 (by omega : (0 : Int) ≤ q) (by omega) d0 hx ha (by omega) M B1 tg quad.1 g1 g3 q2 near W2 W3 hP hX mar (by omega) d1 xc
/-- **The lower bound**, as long as `b / a²` is smaller than the bound -/
theorem Cor3.full (h : Cor3 R L a b D sb sa c μ τ β p s) (aR : a * R ≤ 6000 * b) {x : Int} (hx : 100000 ≤ x) (ax : 1000000000000000000 * (x * x) ≤ a) (bx : 1000000000000000000 * (x * x) * a ≤ b) (hY : 2 * x * (a * excess (gb sb) b) ≤ b)
    (hL : 2 * x ≤ L) {d : Nat} (hd : n + d = 3 * b) (mar : 1000 * ((a : Int) * a) ≤ x * (tn d * (a * a) - td d * b)) :
    ∃ i k l : Nat, Rng m i k l ∧ tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (crossings D : Int) + 4 * saving m n i k l := by
  by_cases B : ∃ i k l : Nat, Rng m i k l ∧ tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (crossings D : Int) + 4 * saving m n i k l
  · exact B
  exfalso
  have B : ∀ i k l : Nat, Rng m i k l → 4 * (crossings D : Int) + 4 * saving m n i k l < tri a (3 * a - m) * tri b (3 * b - n) := fun i k l hi => Int.not_le.1 fun g => B ⟨i, k, l, hi, g⟩
  have z := h.drw.reg.sizes
  have r5 := h.r5
  have hm := h.drw.hm
  have hd2 : d ≤ 2 := by have := h.drw.hn2; omega
  have aa := mul_self_nonneg (a : Int)
  have rd : (td d : Int) * b ≤ tn d * (a * a) := by
    refine Int.not_lt.1 fun g => ?_
    have := Int.mul_nonneg (by omega : 0 ≤ x) (by omega : 0 ≤ (td d : Int) * b - tn d * (a * a))
    have e : x * ((td d : Int) * b - tn d * (a * a)) = -(x * (tn d * (a * a) - td d * b)) := by grind
    have := Int.mul_pos (by omega : 0 < (a : Int)) (by omega : 0 < (a : Int))
    omega
  have r2 := bound_max hd2 aa rd
  have xx := Int.mul_le_mul_of_nonneg_right hx (by omega : 0 ≤ x)
  have r3 : 1000000 * (a : Int) ≤ b := Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega : 1000000 ≤ 1000000000000000000 * (x * x)) (by omega)) bx
  have B0 := btr_of_saving hm hd hd2 (by omega) (by omega) r2 B
  have ha : 100 * x ≤ a := by omega
  -- the sizes of the groups
  obtain ⟨H, _, H4, He, H2⟩ := h.drw.dev_b3 r5
  have y0 := excess_nonneg (gb sb) b
  have xH : x * (a * H) ≤ b := by
    have e : 2 * (x * (a * (excess (gb sb) b + 2))) = 2 * x * (a * excess (gb sb) b) + 4 * (x * a) := by grind
    have p1 := Int.mul_le_mul_of_nonneg_right (by omega : 4 * x ≤ 1000000000000000000 * (x * x)) (by omega : 0 ≤ (a : Int))
    rw [Int.mul_assoc] at p1
    rw [He]; omega
  -- the numbers of special edges
  obtain ⟨k, hk⟩ : ∃ k, k = ct (OS D sb sa p) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = ct (OS (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s) := ⟨_, rfl⟩
  obtain ⟨k0, l0, _⟩ := h.kl
  rw [← hk] at k0
  rw [← hl] at l0
  obtain ⟨f1, f3, f5⟩ := h.toCor.first aR B0 (by omega) ax bx hk hl
  obtain ⟨δ, d0, d1, up⟩ := part_num (b := b) (by omega : 1 ≤ x) (by omega)
  have g1 : 2 * (a * k) ≤ b + δ := by have := up _ f1; omega
  have g3 : 2 * (a * l) ≤ b + δ := by have := up _ f3; omega
  have hδ : 1000 * δ ≤ b := Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega : 1000 ≤ x) d0) d1
  have kb := spec_saving (by omega) k0 g1 hδ (by omega) r2
  have lb := spec_saving (by omega) l0 g3 hδ (by omega) r2
  have hS := surplus_small (a := a) (b := b) (by omega : 1000 ≤ x) (by omega) (by omega) r5 SP_nonneg f5
  have fin := fun (i : Nat) (hi : i ≤ 2) (key : Far d i μ τ β b (a * a)) => h.far_false (by omega) H2 H4 xH hx ha hL r2 hk hl d0 d1 g1 g3 kb lb hS hd hi key B
  have sm := h.sum
  rcases sizes_far hd2 (by omega : μ + τ + β = d) with r | r | r
  · obtain ⟨i, hi, r⟩ : ∃ i, i ≤ 2 ∧ Row d i μ τ β := r.elim (fun r => ⟨0, by decide, r⟩) fun r => r.elim (fun r => ⟨1, by decide, r⟩) fun r => ⟨2, by decide, r⟩
    obtain ⟨⟨v1, v2, v3⟩, v4, v5, v6, _⟩ := r.num hd2 hi
    by_cases E0 : i = 0 → 10 * k ≤ 9 * a ∧ 10 * l ≤ 9 * a
    · -- the drawing is one of the drawings of the formula
      obtain ⟨K, hK⟩ : ∃ K : Nat, (K : Int) = k := ⟨_, Int.toNat_of_nonneg k0⟩
      obtain ⟨K', hK'⟩ : ∃ K' : Nat, (K' : Int) = l := ⟨_, Int.toNat_of_nonneg l0⟩
      obtain ⟨e, he⟩ : ∃ e : Nat, (e : Int) = β - τ := ⟨_, Int.toNat_of_nonneg (by omega)⟩
      obtain ⟨e', he'⟩ : ∃ e' : Nat, (e' : Int) = β - μ := ⟨_, Int.toNat_of_nonneg (by omega)⟩
      have p1 : pos (β - τ) = β - τ := pos_of_nonneg (by omega)
      have p2 : pos (β - μ) = β - μ := pos_of_nonneg (by omega)
      have va := Int.mul_le_mul_of_nonneg_right v6 (by omega : 0 ≤ (a : Int))
      have M := h.master_sharp (e := e) (e' := e') hk hl kb lb (by omega : 100 ≤ x) hL hS (by omega) hK hK' (by omega) (by omega) (fun f => (E0 (by omega)).1) fun f => (E0 (by omega)).2
      obtain ⟨k', l', kl, w⟩ := r.saving (n := n) (b := b) (K := K) (K' := K') hm hd hd2 hi (by omega) he he'
      rw [hK, hK'] at w
      rw [p1, p2] at M
      have := best_num M (h.corr_eq.trans (by omega)) v4 w
      have k2 := spec_m hm (by omega) g1 hδ r2
      have l2 := spec_m hm (by omega) g3 hδ r2
      have := B i k' l' ⟨hi, fun f => by have := E0 f; omega, by omega, by omega⟩
      omega
    · -- there are too many special edges for groups of almost the same size
      obtain ⟨rfl, E0⟩ := Classical.not_imp.1 E0
      have q1 : ∀ k : Int, 9 * a < 10 * k → 2 * (a * k) ≤ b + δ → 16 * ((a : Int) * a) ≤ 10 * b := fun k g g' => by
        have := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt g) (by omega : 0 ≤ (a : Int))
        have e1 : (a : Int) * (9 * a) = 9 * (a * a) := Int.mul_left_comm _ _ _
        have e2 : (a : Int) * (10 * k) = 10 * (a * k) := Int.mul_left_comm _ _ _
        omega
      exact fin 1 (by decide) (r.big hd2 aa ((by omega : 9 * a < 10 * k ∨ 9 * a < 10 * l).elim (fun g => q1 k g g1) fun g => q1 l g g3))
  · exact h.third_false r (by omega) H2 H4 xH hx ha hL r2 mar hk hl d0 d1 g1 g3 kb lb hS hd B
  · obtain ⟨i, hi, key⟩ := r.mix hd2 (by omega : (0 : Int) ≤ b) rd
    exact fin i hi key
end
end BookCrossing.Stable
