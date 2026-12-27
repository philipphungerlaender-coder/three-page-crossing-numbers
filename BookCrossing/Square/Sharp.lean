import BookCrossing.Square.Numbers
/-!
# The lower bound if two vertices are missing in one group of the first part

`Cor.sharp`: below the threshold no drawing is better than the formula, for all sizes of the groups of the second part.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

theorem bonus_one (k : Nat) : 4 * (bonus 1 k : Int) ≤ k * k := by
  have h : 4 * bonus 1 k ≤ k * k := by
    have e : bonus 1 k = (k - 1) * (k - 1) / 4 := rfl
    have := Nat.mul_le_mul (Nat.sub_le k 1) (Nat.sub_le k 1)
    omega
  exact_mod_cast h
theorem bonus_one_ge (k : Nat) : (k : Int) * k - 2 * k - 2 ≤ 4 * (bonus 1 k : Int) := by
  rcases k with _ | j
  · decide
  · have e : bonus 1 (j + 1) = j * j / 4 := rfl
    have h : j * j ≤ 4 * bonus 1 (j + 1) + 3 := by omega
    have h' : ((j * j : Nat) : Int) ≤ ((4 * bonus 1 (j + 1) + 3 : Nat) : Int) := Int.ofNat_le.2 h
    push_cast at h' ⊢
    grind
theorem bonus_zero (k : Nat) : 2 * (bonus 0 k : Int) = k * k - k := by
  have e : bonus 0 k = k * (k - 1) / 2 := rfl
  have h : 2 * bonus 0 k + k = k * k := by
    rcases k with _ | j
    · rfl
    · rw [Nat.add_sub_cancel] at e
      have h1 : (j + 1) * j % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one j with g | g
        · rw [Nat.mul_mod, g, Nat.mul_zero]
        · rw [Nat.mul_mod, Nat.add_mod, g]
      have h2 : (j + 1) * (j + 1) = (j + 1) * j + (j + 1) := Nat.mul_add_one _ _
      omega
  have h' : ((2 * bonus 0 k + k : Nat) : Int) = ((k * k : Nat) : Int) := congrArg _ h
  push_cast at h'
  omega

/-- there are fewer special edges than vertices in a group of the first part -/
theorem few_spec {a b k : Int} (ha : 1 ≤ a) (hk : 0 ≤ k) (kb : 100 * (k * k) ≤ 34 * b) (h7 : 100 * b ≤ 134 * (a * a)) : 10 * k ≤ 9 * a := by
  refine Int.not_lt.1 fun g => ?_
  have := Int.mul_le_mul (Int.le_of_lt g) (Int.le_of_lt g) (by omega) (by omega)
  have e : 10 * k * (10 * k) = 100 * (k * k) := by grind
  have e2 : 9 * a * (9 * a) = 81 * (a * a) := by grind
  have := Int.mul_pos (by omega : 0 < a) (by omega : 0 < a)
  omega

/-- the difference of two sizes as a natural number -/
theorem one_pos {x y : Int} {e : Nat} (he : (e : Int) = pos (y - x)) (h : x < y) : 1 ≤ e := by unfold pos at he; omega
/-- the larger one of the two numbers of special edges -/
theorem max_spec {a b δ k l C : Int} {K K' e e' : Nat} (hK : (K : Int) = k) (hK' : (K' : Int) = l) (k0 : 0 ≤ k) (l0 : 0 ≤ l) (h1 : 2 * (a * k) ≤ b + δ) (h2 : 2 * (a * l) ≤ b + δ) (kb : 100 * (k * k) ≤ C * b) (lb : 100 * (l * l) ≤ C * b) :
    ∃ W : Int, 0 ≤ W ∧ 2 * (a * W) ≤ b + δ ∧ k * k + l * l - k * l ≤ W * W ∧ 2 * ((max (kappa e K) (kappa e' K') : Nat) : Int) ≤ W * W ∧ (1 ≤ e → 1 ≤ e' → 4 * ((max (kappa e K) (kappa e' K') : Nat) : Int) ≤ W * W) ∧ 100 * (W * W) ≤ C * b := by
  have b1 := kappa_le e K
  have b2 := kappa_le e' K'
  have b3 := bonus_one K
  have b4 := bonus_one K'
  rw [hK] at b1 b3
  rw [hK'] at b2 b4
  have mm : max (kappa e K) (kappa e' K') = kappa e K ∨ max (kappa e K) (kappa e' K') = kappa e' K' := by omega
  rcases (by omega : l ≤ k ∨ k ≤ l) with g | g
  · have j1 := Int.mul_le_mul_of_nonneg_right g l0
    have j2 := Int.mul_le_mul g g l0 k0
    refine ⟨k, k0, h1, by omega, ?_, fun e1 e2 => ?_, kb⟩
    · rcases mm with r | r <;> rw [r] <;> omega
    · have a1 := kappa_anti (k := K) e1
      have a2 := kappa_anti (k := K') e2
      rcases mm with r | r <;> rw [r] <;> omega
  · have j1 := Int.mul_le_mul_of_nonneg_left g k0
    have j2 := Int.mul_le_mul g g k0 l0
    refine ⟨l, l0, h2, by omega, ?_, fun e1 e2 => ?_, lb⟩
    · rcases mm with r | r <;> rw [r] <;> omega
    · have a1 := kappa_anti (k := K) e1
      have a2 := kappa_anti (k := K') e2
      rcases mm with r | r <;> rw [r] <;> omega

section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int} {p s : Fin m}
/-- the best sizes of the groups -/
theorem Cor.best_sizes (h : Cor R L a b D sb sa c μ τ β p s) (r : 0 ≤ μ ∧ μ ≤ β ∧ 0 ≤ τ ∧ τ ≤ β ∧ β ≤ 1) (hab : 1 ≤ a ∧ 1 ≤ b) {k l P : Int} {K K' e e' : Nat} (hK : (K : Int) = k) (hK' : (K' : Int) = l) (he : (e : Int) = pos (β - τ))
    (he' : (e' : Int) = pos (β - μ)) (P0 : 0 ≤ P)
    (M : tri a (3 * a - m) * tri b (3 * b - n) + 4 * ((a - 1) * (k * k + l * l)) - 4 * ((k + l) * b) - 4 * ((a - 1) * (k * pos (β - τ) + l * pos (β - μ))) + 4 * ((k + l) * β) + 4 * (k * l) + P ≤
        4 * crossings D + (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) + 4 * (max (kappa e K) (kappa e' K') : Nat))
    (B : ∀ k l : Nat, 4 * (crossings D : Int) + 4 * w m n k l < tri a (3 * a - m) * tri b (3 * b - n)) : False := by
  have sm := h.sum
  have hn2 := h.drw.hn2
  obtain ⟨e1, e1', k', l', y1, y2, hw⟩ := w_main (n := n) (b := b) h.drw.hm (by omega) ⟨r.1, r.2.1⟩ ⟨r.2.2.1, r.2.2.2.1⟩ r.2.2.2.2 hn2 hab.1 hab.2 K K'
  have ee : e1 = e := by unfold pos at he; omega
  have ee' : e1' = e' := by unfold pos at he'; omega
  subst ee ee'
  have kb : ∀ e k : Nat, e ≤ 1 → kappa e k = bonus e k := fun e k h => by
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;> rfl
  rw [kb e1 K (by unfold pos at he; omega), kb e1' K' (by unfold pos at he'; omega)] at M
  have B2 := B k' l'
  rw [hw, hK, hK'] at B2
  have c0 : (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) = 0 := by
    rw [h.corr_eq]
    obtain ⟨m1, m2, m3⟩ : (μ = 0 ∨ μ = 1) ∧ (τ = 0 ∨ τ = 1) ∧ (β = 0 ∨ β = 1) := by omega
    rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl <;> rcases m3 with rfl | rfl <;> omega
  rw [c0] at M
  have f1 : pos (β - τ) = β - τ := by unfold pos; omega
  have f2 : pos (β - μ) = β - μ := by unfold pos; omega
  rw [f1, f2] at M
  have e2 : ((a : Int) - 1) * (k * k + l * l) - (k + l) * b - (a - 1) * (k * (β - τ) + l * (β - μ)) + (k + l) * β =
      k * (V0 a b β + τ * (a - 1)) + l * (V0 a b β + μ * (a - 1)) + (a - 1) * (k * k - k) + (a - 1) * (l * l - l) := by unfold V0; grind
  omega
/-- **The lower bound below the threshold.** `t / u` is less than `4 - 8 √2 / 3`, or less than `4 / 9` if `n` leaves the remainder 2 modulo 3. -/
theorem Cor.sharp (h : Cor R L a b D sb sa c μ τ β p s) {x t u : Int} (T : Thin x R a b (gb sb)) (hx : 1000 ≤ x) (xu : 500 * (u * u) ≤ x) (ha : 100 * x ≤ a) (hL : 2 * x ≤ L)
    (ht : 0 ≤ t) (u0 : 1 ≤ u) (thr0 : 3 * (b : Int) - n ≠ 1 → t < u ∧ 72 * (t * u) < 16 * (u * u) + 9 * (t * t)) (thr1 : 3 * (b : Int) - n = 1 → 9 * t < 4 * u) (hb : u * b ≤ 3 * (t * (a * a)) + u) :
    ∃ k l : Nat, tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (crossings D : Int) + 4 * w m n k l := by
  by_cases B : ∃ k l : Nat, tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (crossings D : Int) + 4 * w m n k l
  · exact B
  exfalso
  have B : ∀ k l : Nat, 4 * (crossings D : Int) + 4 * w m n k l < tri a (3 * a - m) * tri b (3 * b - n) := fun k l => Int.not_le.1 fun g => B ⟨k, l, g⟩
  have z := h.drw.reg.sizes
  have r3 := h.drw.reg.r3
  have r5 := h.drw.reg.r5
  have hn := h.drw.hn
  have hn2 := h.drw.hn2
  have uu := mul_self_nonneg u
  have aa : (a : Int) ≤ a * a := by have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ (a : Int)) (by omega : 0 ≤ (a : Int)); omega
  have uu1 : u ≤ u * u := by have := Int.mul_le_mul_of_nonneg_left u0 (by omega : 0 ≤ u); omega
  have h70 : 3 * (b : Int) - n ≠ 1 → 100 * (b : Int) ≤ 70 * (a * a) ∧ (a : Int) * a * (a * a) ≤ 2 * (u * u * (16 * (a * a * (a * a)) - 24 * (a * a * b) + b * b)) := fun g => threshold ht (thr0 g).1 (thr0 g).2 hb (by omega) (by omega)
  have h71 : 3 * (b : Int) - n = 1 → 100 * (b : Int) ≤ 134 * (a * a) ∧ (a : Int) * a ≤ u * (8 * (a * a) - 6 * b) := fun g => threshold_two (thr1 g) hb u0 (by omega)
  have h7 : 100 * (b : Int) ≤ 134 * (a * a) := by
    by_cases g : 3 * (b : Int) - n = 1
    · exact (h71 g).1
    · have := (h70 g).1; omega
  -- the numbers of special edges
  obtain ⟨k, hk⟩ : ∃ k, k = ct (OS D sb sa p) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = ct (OS (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s) := ⟨_, rfl⟩
  obtain ⟨k0, l0, _⟩ := h.kl
  rw [← hk] at k0
  rw [← hl] at l0
  obtain ⟨K, hK⟩ : ∃ K : Nat, (K : Int) = k := ⟨_, Int.toNat_of_nonneg k0⟩
  obtain ⟨K', hK'⟩ : ∃ K' : Nat, (K' : Int) = l := ⟨_, Int.toNat_of_nonneg l0⟩
  obtain ⟨f1, _, f3, _, f5⟩ := h.first (by omega) T hk hl (.of_w h.drw.hm h.drw.hn h.drw.hn2 B)
  obtain ⟨δ, d0, d1, up⟩ := part_num (b := b) (by omega : 1 ≤ x) (by omega)
  have g1 := up _ f1
  have g3 := up _ f3
  have hδ : 1000 * δ ≤ b := Int.le_trans (Int.mul_le_mul_of_nonneg_right hx d0) d1
  have kb := spec_small (a := a) (b := b) (k := k) (δ := δ) (by omega) k0 (by omega) hδ (by omega) h7
  have lb := spec_small (a := a) (b := b) (k := l) (δ := δ) (by omega) l0 (by omega) hδ (by omega) h7
  -- the surplus
  have hS := surplus_small (a := a) (b := b) hx (by omega) (by omega) r5 SP_nonneg f5
  -- the number of crossings
  obtain ⟨e, he⟩ : ∃ e : Nat, (e : Int) = pos (β - τ) := ⟨_, Int.toNat_of_nonneg (pos_nonneg _)⟩
  obtain ⟨e', he'⟩ : ∃ e' : Nat, (e' : Int) = pos (β - μ) := ⟨_, Int.toNat_of_nonneg (pos_nonneg _)⟩
  obtain ⟨P, E, P0, hP, _, _, E0, M⟩ := h.master hk hl (by omega) (by omega) (by omega) ha hL hS hK hK' he he'
  have E0 := E0 (few_spec (by omega) k0 kb h7) (few_spec (by omega) l0 lb h7)
  rw [E0, Int.mul_zero, Int.add_zero] at M
  have sm := h.sum
  obtain ⟨H, H1, H2, H3, H4⟩ := T.t4
  have cr := h.corr_H H1 H2 H4
  have aH := Int.mul_nonneg (by omega : 0 ≤ (a : Int)) (by omega : 0 ≤ H)
  have xH : x * (a * H) ≤ b ∧ 1000 * (a * H) ≤ b := by
    have x1 := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ x) (by omega : 0 ≤ x)
    have p1 := Int.mul_le_mul_of_nonneg_right (by omega : x ≤ 4000000 * (x * x)) aH
    have p2 := Int.mul_le_mul_of_nonneg_right hx aH
    omega
  have dβ := H2 _ (pl_lt c 2)
  rw [h.u2] at dβ
  -- the best number of special edges
  have g0 := Nat.div_add_mod b (2 * a)
  have g2 := Nat.mod_lt b (by omega : 2 * a > 0)
  generalize b / (2 * a) = q at g0
  have g4 : ((2 * a * q : Nat) : Int) = 2 * (a * q) := by push_cast; exact Int.mul_assoc _ _ _
  have B1 := B q q
  have wd := w_diag (n := n) (b := b) h.drw.hm q
  have quad := quad_num (a := a) (b := b) (k := k) (l := l) (q := q) (by omega) (by omega) (by omega)
  obtain ⟨G, hG⟩ : ∃ G : Int, ((3 * (b : Int) - n) = 0 ∧ G = 0) ∨ ((3 * (b : Int) - n) = 1 ∧ G = 2) ∨ ((3 * (b : Int) - n) = 2 ∧ G = 1) := by
    rcases (by omega : (3 * (b : Int) - n) = 0 ∨ (3 * (b : Int) - n) = 1 ∨ (3 * (b : Int) - n) = 2) with g | g | g
    · exact ⟨0, Or.inl ⟨g, rfl⟩⟩
    · exact ⟨2, Or.inr (Or.inl ⟨g, rfl⟩)⟩
    · exact ⟨1, Or.inr (Or.inr ⟨g, rfl⟩)⟩
  have u0' := pos_nonneg (β - τ)
  have u0'' := pos_nonneg (β - μ)
  -- the larger one of the two numbers
  have qa : (q : Int) ≤ a := by
    refine Int.le_of_mul_le_mul_left (a := (a : Int)) ?_ (by omega)
    omega
  obtain ⟨W, W0, W1, W2, W3, W4, W5⟩ := max_spec (e := e) (e' := e') hK hK' k0 l0 (by omega : 2 * (a * k) ≤ b + δ) (by omega : 2 * (a * l) ≤ b + δ) kb lb
  have near := near_sq (a := a) (b := b) (M := W) (k0 := q) (δ := δ) (by omega) W0 d0 (by omega) (by omega) r5 W1 (by omega)
  have bo : ∃ bo : Int, 0 ≤ bo ∧ (3 * (b : Int) - n ≠ 1 → 2 * bo = q * q - q) ∧ (3 * (b : Int) - n = 1 → (q : Int) * q - 2 * q - 2 ≤ 4 * bo) ∧
      2 * ((q : Int) * b) - 2 * ((a - 1) * ((q : Int) * q)) + G * ((a - 1) * (q : Int)) - 2 * q - q * q + bo ≤ w m n q q := by
    have b1 := bonus_zero q
    rcases hG with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have := wd.1 (by omega)
      exact ⟨(bonus 0 q : Nat), Int.natCast_nonneg _, fun _ => b1, fun g => by omega, by rw [Int.zero_mul]; omega⟩
    · have := wd.2.1 (by omega)
      exact ⟨(bonus 1 q : Nat), Int.natCast_nonneg _, fun g => absurd r g, fun _ => bonus_one_ge q, by omega⟩
    · have := wd.2.2 (by omega)
      exact ⟨(bonus 0 q : Nat), Int.natCast_nonneg _, fun _ => b1, fun g => by omega, by rw [Int.one_mul]; omega⟩
  obtain ⟨bo, bo0, bo1, bo2, bo3⟩ := bo
  have G02 : 0 ≤ G ∧ G ≤ 2 := by rcases hG with r | r | r <;> omega
  have cn := compare_num (a := a) (b := b) (k0 := q) (δ := δ) k0 l0 u0' u0'' G02.1 M B1 bo3 quad.1 (by omega) (by omega) (by omega)
  have hV : 0 ≤ 2 * vq μ τ β + bm β := by have := vq_nonneg μ τ β; have := bm_nonneg β; omega
  have Y0 : 0 < (a : Int) * a := Int.mul_pos (by omega) (by omega)
  have other : pos (β - τ) + pos (β - μ) + 1 ≤ G ∨ (G ≤ pos (β - τ) + pos (β - μ) ∧ (21 * (pos (β - τ) + pos (β - μ) - G) + 14) * b ≤ 10 * P) → False := fun s =>
    other_num (a := a) (b := b) (δ := δ) (M := W) (k := k) (l := l) (k0 := q) (P := P) (H := H) (β := β) (G := G) (g := pos (β - τ) + pos (β - μ)) (cr := (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n))) (mx := (max (kappa e K) (kappa e' K') : Nat))
      (by omega) hδ d0 (by omega) qa (by omega) G02 (by omega) kb lb k0 l0 W5 W3 W2 near (by omega) H4 (by omega) P0 s (by omega)
  rcases sizes_cases sm hG with s | s
  · exact h.best_sizes s (by omega) hK hK' he he' P0 M B
  · rcases s with s | ⟨s1, s2, s3⟩ | ⟨s1, s2, s3, s4, s5, s6⟩
    · exact other (Or.inl s)
    · refine other (Or.inr ⟨s1, ?_⟩)
      by_cases g : 3 * (b : Int) - n = 1
      · exact pay_num (c1 := 100) (c3 := 134) (by omega) (Int.le_of_lt Y0) (by omega) hV hP (by decide) (h71 g).1 (by have := s3 g; omega)
      · exact pay_num (c1 := 100) (c3 := 70) (by omega) (Int.le_of_lt Y0) (by omega) hV hP (by decide) (h70 g).1 (by have := s2 g; omega)
    · -- the critical sizes
      have e1 := one_pos he s4
      have e2 := one_pos he' s5
      have W6 := W4 e1 e2
      have βkl := Int.mul_nonneg (by omega : 0 ≤ k + l) (by omega : 0 ≤ β)
      have xa := Int.mul_le_mul_of_nonneg_right (by omega : x ≤ a) (by omega : 0 ≤ (a : Int))
      have xc := Int.le_trans (Int.mul_le_mul_of_nonneg_left cr (by omega : 0 ≤ x)) xH.1
      have Yx := Int.mul_nonneg (by omega : 0 ≤ x - 6) (Int.le_of_lt Y0)
      by_cases g : 3 * (b : Int) - n = 1
      · exact crit_fin_two (by omega) xu u0 (by omega) r5 Y0 d1 xa xc (Int.le_trans (Int.mul_le_mul_of_nonneg_right (s3 g) Yx) hP) (h71 g).2 (by omega) s1 (bo2 g) βkl W2 W6 near qa cn
      · exact crit_fin (by omega) xu u0 (by omega) d0 W0 (by omega) (by omega) (h70 g).1 d1 xa xc W1 (by omega) (by omega) (Int.le_trans (Int.mul_le_mul_of_nonneg_right (s2 g) Yx) hP) (h70 g).2 (by omega) s1 (bo1 g) βkl W2 W6 cn
end
end BookCrossing.Stable
