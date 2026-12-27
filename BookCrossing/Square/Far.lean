import BookCrossing.Square.Third
import BookCrossing.Ratio.Table
/-!
# All sizes of the groups of the second part

The best sizes are those of the formula `saving` with `i ≤ 2` (`Best`), as long as `n / m²` is less than `26 / 27`, `40 / 33` and `17 / 18` for `n ≡ 0, 2, 1 (mod 3)`. In terms of `a` and `b` these are the bounds `26 / 9`, `40 / 11` and `17 / 6` for `b / a²` (`tn`, `td`).
At these bounds the sizes in the formula with `i = 3` (`Third`) become better, see `third_num`. `sizes_far` compares all other sizes with the best ones, with a margin that is a fixed multiple of `b`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

/-- the sizes in the formula with `i`, where the two larger groups may be exchanged -/
def Row (d i : Nat) (μ τ β : Int) : Prop := β = short d i ∧ ((β - τ = gap2 d i ∧ β - μ = gap1 d i) ∨ (β - τ = gap1 d i ∧ β - μ = gap2 d i))
def Best (d : Nat) (μ τ β : Int) : Prop := Row d 0 μ τ β ∨ Row d 1 μ τ β ∨ Row d 2 μ τ β
/-- the bound for `b / a²`, where `n = 3 b - d` -/
def tn : Nat → Nat
  | 0 => 26 | 1 => 40 | _ => 17
def td : Nat → Nat
  | 0 => 9 | 1 => 11 | _ => 6
/-- 1 if one of the two corners has groups without a difference -/
def flat (μ τ β : Int) : Int := if τ < β ∧ μ < β then 0 else 1
/-- The difference between the sizes with the numbers `N`, `g`, `H` and the sizes in the formula with `i`, minus the margin. Here `b / Y` stands for `b / a²`. -/
def diff (d i : Nat) (N g H b Y : Int) : Int := b * (8000 * ((gap2 d i + gap1 d i : Nat) - g) - 3680 * H - 300) + Y * (4000 * N - 16000 * more d i - N - g)
/-- For `b ≤ Y / 2` the formula with `i = 0` is better, and for larger `b` up to the bound one of the three formulas. -/
def Mar (d : Nat) (N g H : Int) : Prop := (0 ≤ diff d 0 N g H 0 1 ∧ 0 ≤ diff d 0 N g H 1 2) ∧
  ((0 ≤ diff d 0 N g H 1 2 ∧ 0 ≤ diff d 0 N g H (tn d) (td d)) ∨ (0 ≤ diff d 1 N g H 1 2 ∧ 0 ≤ diff d 1 N g H (tn d) (td d)) ∨ (0 ≤ diff d 2 N g H 1 2 ∧ 0 ≤ diff d 2 N g H (tn d) (td d)))
instance (d i : Nat) (μ τ β : Int) : Decidable (Row d i μ τ β) := by unfold Row; infer_instance
instance (d : Nat) (μ τ β : Int) : Decidable (Best d μ τ β) := by unfold Best; infer_instance
instance (d : Nat) (N g H : Int) : Decidable (Mar d N g H) := by unfold Mar; infer_instance

/-- the sizes with `0 ≤ β ≤ 6` -/
theorem sizes_small : ∀ d, d < 3 → ∀ B : Nat, B < 7 → ∀ t : Nat, t < 19 → d + t ≤ 3 * B → Best d ((d : Int) - B - (B - t)) (B - t) B ∨ Third d ((d : Int) - B - (B - t)) (B - t) B ∨
    Mar d (2 * vq ((d : Int) - B - (B - t)) (B - t) B + bm B) (pos (B - (B - t)) + pos (B - ((d : Int) - B - (B - t)))) (flat ((d : Int) - B - (B - t)) (B - t) B) := by decide +kernel
/-- **All other sizes** -/
theorem sizes_far {d : Nat} {μ τ β : Int} (hd : d ≤ 2) (sm : μ + τ + β = d) : Best d μ τ β ∨ Third d μ τ β ∨ Mar d (2 * vq μ τ β + bm β) (pos (β - τ) + pos (β - μ)) (flat μ τ β) := by
  by_cases f : τ ≤ β ∧ μ ≤ β ∧ β ≤ 6
  · obtain ⟨B, rfl⟩ : ∃ B : Nat, β = B := ⟨β.toNat, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t : Nat, τ = B - t := ⟨(B - τ).toNat, by omega⟩
    obtain rfl : μ = (d : Int) - B - (B - t) := by omega
    exact sizes_small d (by omega) B (by omega) t (by omega) (by omega)
  · right; right
    have b0 := bm_nonneg β
    have b1 : β ≤ -1 → 2 ≤ bm β := fun e => by
      have := Int.mul_le_mul (by unfold pos; omega : 1 ≤ pos (-β)) (by unfold pos; omega : 2 ≤ pos (-β) + 1) (by decide) (pos_nonneg _)
      unfold bm; omega
    have t0 : ∀ x : Int, 0 ≤ x * (x - 1) ∧ -2 * x ≤ x * (x - 1) ∧ -4 * x - 2 ≤ x * (x - 1) ∧ -6 * x - 6 ≤ x * (x - 1) ∧ -8 * x - 12 ≤ x * (x - 1) ∧ -12 * x - 30 ≤ x * (x - 1) ∧ 6 * x - 12 ≤ x * (x - 1) ∧ 8 * x - 20 ≤ x * (x - 1) := fun x => by
      have t := tangent x
      have := t 0
      have := t (-1)
      have := t (-2)
      have := t (-3)
      have := t (-4)
      have := t (-6)
      have := t 3
      have := t 4
      omega
    have t1 := t0 μ
    have t2 := t0 τ
    have t3 := t0 β
    clear t0
    have fl : flat μ τ β = 0 ∧ τ < β ∧ μ < β ∨ flat μ τ β = 1 ∧ ¬(τ < β ∧ μ < β) := by
      unfold flat; split
      · exact Or.inl ⟨rfl, by omega⟩
      · exact Or.inr ⟨rfl, by omega⟩
    generalize flat μ τ β = H at *
    unfold Mar diff vq
    generalize μ * (μ - 1) = x at *
    generalize τ * (τ - 1) = y at *
    generalize β * (β - 1) = z at *
    generalize bm β = w at *
    have p0 : ∀ x : Int, 0 ≤ x → pos x = x := fun x h => pos_of_nonneg h
    have p1 : ∀ x : Int, x ≤ 0 → pos x = 0 := fun x h => pos_of_neg h
    by_cases g : τ ≤ β <;> by_cases g' : μ ≤ β
    · rw [ite_eq_left ⟨g, g'⟩, p0 _ (by omega), p0 _ (by omega)]
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;> simp only [gap2, gap1, more, tn, td] <;> refine ⟨⟨?_, ?_⟩, Or.inr (Or.inr ⟨?_, ?_⟩)⟩ <;> omega
    · rw [ite_eq_right (fun e => g' e.2), ite_eq_left g, p0 _ (by omega), p1 _ (by omega)]
      rcases (by omega : d = 0 ∨ d = 1 ∨ (d = 2 ∧ β = τ) ∨ (d = 2 ∧ ¬β = τ)) with rfl | rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [gap2, gap1, more, tn, td]
      · refine ⟨⟨?_, ?_⟩, Or.inr (Or.inl ⟨?_, ?_⟩)⟩ <;> omega
      · refine ⟨⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩ <;> omega
      · refine ⟨⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩ <;> omega
      · refine ⟨⟨?_, ?_⟩, Or.inr (Or.inl ⟨?_, ?_⟩)⟩ <;> omega
    · rw [ite_eq_right (fun e => g e.1), ite_eq_right g, ite_eq_left g', p1 _ (by omega), p0 _ (by omega)]
      rcases (by omega : d = 0 ∨ d = 1 ∨ (d = 2 ∧ β = μ) ∨ (d = 2 ∧ ¬β = μ)) with rfl | rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [gap2, gap1, more, tn, td]
      · refine ⟨⟨?_, ?_⟩, Or.inr (Or.inl ⟨?_, ?_⟩)⟩ <;> omega
      · refine ⟨⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩ <;> omega
      · refine ⟨⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩ <;> omega
      · refine ⟨⟨?_, ?_⟩, Or.inr (Or.inl ⟨?_, ?_⟩)⟩ <;> omega
    · rw [ite_eq_right (fun e => g e.1), ite_eq_right g, ite_eq_right g', p1 _ (by omega), p1 _ (by omega)]
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;> simp only [gap2, gap1, more, tn, td]
      · refine ⟨⟨?_, ?_⟩, Or.inr (Or.inl ⟨?_, ?_⟩)⟩ <;> omega
      · refine ⟨⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩ <;> omega
      · refine ⟨⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩ <;> omega

/-! ## Numbers -/
/-- one of the three formulas is better for every `b` up to the bound -/
theorem Mar.mix {d : Nat} {N g H b Y : Int} (hd : d ≤ 2) (h : Mar d N g H) (hb : 0 ≤ b) (h8 : td d * b ≤ tn d * Y) : ∃ i, i ≤ 2 ∧ 0 ≤ diff d i N g H b Y := by
  have two : ∀ i s t p q p' q', 0 ≤ s → 0 ≤ t → 0 ≤ diff d i N g H p q → 0 ≤ diff d i N g H p' q' → 0 ≤ diff d i N g H (s * p + t * p') (s * q + t * q') := fun i s t p q p' q' s0 t0 h1 h2 => by
    have e : diff d i N g H (s * p + t * p') (s * q + t * q') = s * diff d i N g H p q + t * diff d i N g H p' q' := by unfold diff; grind
    rw [e]; exact Int.add_nonneg (Int.mul_nonneg s0 h1) (Int.mul_nonneg t0 h2)
  have pos1 : ∀ i (r : Int), 0 < r → 0 ≤ diff d i N g H (r * b) (r * Y) → 0 ≤ diff d i N g H b Y := fun i r r0 h => by
    have e : diff d i N g H (r * b) (r * Y) = r * diff d i N g H b Y := by unfold diff; grind
    rw [e] at h
    exact Int.not_lt.1 fun f => by have := Int.mul_lt_mul_of_pos_left f r0; omega
  by_cases f : 2 * b ≤ Y
  · have k := two 0 (Y - 2 * b) b 0 1 1 2 (by omega) (by omega) h.1.1 h.1.2
    rw [show (Y - 2 * b) * 0 + b * 1 = b by omega, show (Y - 2 * b) * 1 + b * 2 = Y by omega] at k
    exact ⟨0, by decide, k⟩
  · have hi : ∀ i, i ≤ 2 → 0 ≤ diff d i N g H 1 2 ∧ 0 ≤ diff d i N g H (tn d) (td d) → ∃ i, i ≤ 2 ∧ 0 ≤ diff d i N g H b Y := fun i i2 h => by
      have k := two i (tn d * Y - td d * b) (2 * b - Y) 1 2 (tn d) (td d) (by omega) (by omega) h.1 h.2
      have t0 : (0 : Int) < 2 * tn d - td d := by rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;> decide
      rw [show (tn d * Y - td d * b) * 1 + (2 * b - Y) * tn d = (2 * tn d - td d) * b by grind, show (tn d * Y - td d * b) * 2 + (2 * b - Y) * td d = (2 * tn d - td d) * Y by grind] at k
      exact ⟨i, i2, pos1 i _ t0 k⟩
    exact h.2.elim (hi 0 (by decide)) fun h => h.elim (hi 1 (by decide)) (hi 2 (by decide))
/-- for large `b` the formula with `i = 1` is better than the one with `i = 0` -/
theorem diff_one {d : Nat} {N g H b Y : Int} (hd : d ≤ 2) (hY : 0 ≤ Y) (big : 4 * Y ≤ 3 * b) (h : 0 ≤ diff d 0 N g H b Y) : 0 ≤ diff d 1 N g H b Y := by
  have e : ∀ q : Nat, q ≤ 2 → 0 ≤ b * (8000 * (((gap2 d 0 + gap1 d 0 : Nat) : Int) + 3 - g) - 3680 * H - 300) + Y * (4000 * N - 16000 * q - N - g) := fun q hq => by
    have k := Int.mul_nonneg (by omega : (0 : Int) ≤ 2 - q) hY
    unfold diff at h
    simp only [more] at h
    grind
  unfold diff
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
  · exact e 1 (by decide)
  · exact e 2 (by decide)
  · exact e 1 (by decide)
/-- the comparison of the drawing with the formula for `q` special edges at both corners -/
theorem far_sum {T C W cr mx a b k l q u u' β δ P E G Q H Z : Int} (hk : 0 ≤ k) (hl : 0 ≤ l) (hu : 0 ≤ u) (hu' : 0 ≤ u') (hG : 0 ≤ G)
    (m1 : T + 4 * ((a - 1) * (k * k + l * l)) - 4 * ((k + l) * b) - 4 * ((a - 1) * (k * u + l * u')) + 4 * ((k + l) * β) + 4 * (k * l) + P ≤ 4 * C + cr + 4 * mx + 4 * E)
    (m2 : 4 * C + W < T) (m3 : 8 * (q * b) - 8 * ((a - 1) * (q * q)) + 4 * (G * ((a - 1) * q)) - 3 * (q * q) - 32 * q - 4 - 4 * (Q * (a * a)) ≤ W)
    (quad : -(8 * a) ≤ 4 * (a * (k * k + l * l)) - 4 * ((k + l) * b) + 8 * (q * b) - 8 * (a * (q * q))) (h1 : 2 * (a * k) ≤ b + δ) (h2 : 2 * (a * l) ≤ b + δ) (h3 : b ≤ 2 * (a * q) + 2 * a)
    (near : Z ≤ q * q + 3 * δ + 4 * a) (hM : k * k + l * l - k * l ≤ Z) (hmx : 4 * mx ≤ Z + H * Z) :
    P + 2 * (b * (G - (u + u'))) - 2 * (δ * (u + u')) - 4 * (Q * (a * a)) - H * Z < cr + 4 * E + 28 * a + 15 * δ + 4 * (G * a) + 4 * (G * q) + 32 * q + 4 - 4 * ((k + l) * β) := by
  have p1 := Int.mul_le_mul_of_nonneg_right h1 hu
  have p2 := Int.mul_le_mul_of_nonneg_right h2 hu'
  have p3 := Int.mul_le_mul_of_nonneg_left h3 hG
  have p4 := Int.mul_nonneg hk hu
  have p5 := Int.mul_nonneg hl hu'
  have e1 : 2 * (a * k) * u = 2 * (a * (k * u)) := by grind
  have e2 : 2 * (a * l) * u' = 2 * (a * (l * u')) := by grind
  have e3 : (b + δ) * u + (b + δ) * u' = b * (u + u') + δ * (u + u') := by grind
  have e4 : (a - 1) * (k * u + l * u') = a * (k * u) + a * (l * u') - k * u - l * u' := by grind
  have e5 : (a - 1) * (k * k + l * l) = a * (k * k + l * l) - k * k - l * l := by grind
  have e6 : (a - 1) * (q * q) = a * (q * q) - q * q := by grind
  have e7 : G * ((a - 1) * q) = G * (a * q) - G * q := by grind
  have e8 : G * (2 * (a * q) + 2 * a) = 2 * (G * (a * q)) + 2 * (G * a) := by grind
  have e9 : b * (G - (u + u')) = G * b - b * (u + u') := by grind
  rw [e1] at p1
  rw [e2] at p2
  rw [e8] at p3
  rw [e4, e5] at m1
  rw [e6, e7] at m3
  rw [e9]
  omega
/-- **All other sizes** need more crossings than the formula. -/
theorem other_sizes_num {T C W cr mx a b k l q u u' β δ P E G Q H Z N x J : Int} (hk : 0 ≤ k) (hl : 0 ≤ l) (hq : 0 ≤ q) (hu : 0 ≤ u) (hu' : 0 ≤ u') (hG : 0 ≤ G ∧ G ≤ 8) (hN : 0 ≤ N) (hx : 100000 ≤ x) (a0 : 1 ≤ a) (ab : 100000 * a ≤ b) (δ0 : 0 ≤ δ) (hH : H = 0 ∨ H = 1)
    (m1 : T + 4 * ((a - 1) * (k * k + l * l)) - 4 * ((k + l) * b) - 4 * ((a - 1) * (k * u + l * u')) + 4 * ((k + l) * β) + 4 * (k * l) + P ≤ 4 * C + cr + 4 * mx + 4 * E)
    (m2 : 4 * C + W < T) (m3 : 8 * (q * b) - 8 * ((a - 1) * (q * q)) + 4 * (G * ((a - 1) * q)) - 3 * (q * q) - 32 * q - 4 - 4 * (Q * (a * a)) ≤ W)
    (quad : -(8 * a) ≤ 4 * (a * (k * k + l * l)) - 4 * ((k + l) * b) + 8 * (q * b) - 8 * (a * (q * q))) (h1 : 2 * (a * k) ≤ b + δ) (h2 : 2 * (a * l) ≤ b + δ) (h3 : b ≤ 2 * (a * q) + 2 * a)
    (near : Z ≤ q * q + 3 * δ + 4 * a) (hM : k * k + l * l - k * l ≤ Z) (hmx : 4 * mx ≤ Z + H * Z) (Zb : 100 * Z ≤ 92 * b)
    (hP : N * ((x - 6) * (a * a)) ≤ x * P) (key : 0 ≤ b * (8000 * (G - (u + u')) - 3680 * H - 300) + a * a * (4000 * N - 16000 * Q - N - (u + u')))
    (r2 : 11 * b ≤ 40 * (a * a)) (hE : E ≤ k + l) (ka : k ≤ 2 * a) (la : l ≤ 2 * a) (qa : q ≤ 2 * a) (xδ : x * δ ≤ b) (xc : x * cr ≤ b) (hβ : -J ≤ β) (J0 : 0 ≤ J) (xJ : x * (a * J) ≤ b) : False := by
  have s := far_sum hk hl hu hu' hG.1 m1 m2 m3 quad h1 h2 h3 near hM hmx
  obtain ⟨g, hg⟩ : ∃ g, g = u + u' := ⟨_, rfl⟩
  rw [← hg] at s key
  have g0 : 0 ≤ g := by omega
  obtain ⟨Y, hY⟩ : ∃ Y, Y = a * a := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := by rw [hY]; exact mul_self_nonneg a
  rw [← hY] at s key hP r2
  have e0 : b * (8000 * (G - g) - 3680 * H - 300) + Y * (4000 * N - 16000 * Q - N - g) = 8000 * (b * (G - g)) - 3680 * (H * b) - 300 * b + 4000 * (N * Y) - 16000 * (Q * Y) - N * Y - g * Y := by grind
  rw [e0] at key
  -- the term with `H`
  have hz : 4000 * (H * Z) ≤ 3680 * (H * b) := by
    rcases hH with rfl | rfl <;> omega
  -- the small terms
  have g1 : G * a ≤ 8 * a := Int.mul_le_mul_of_nonneg_right hG.2 (by omega)
  have g2 : G * q ≤ 8 * q := Int.mul_le_mul_of_nonneg_right hG.2 hq
  have g3 : -(4 * (a * J)) ≤ (k + l) * β := by
    have q1 := Int.mul_nonneg (by omega : 0 ≤ k + l) (by omega : 0 ≤ β + J)
    have q2 := Int.mul_le_mul_of_nonneg_right (by omega : k + l ≤ 4 * a) J0
    have e1 : (k + l) * (β + J) = (k + l) * β + (k + l) * J := Int.mul_add _ _ _
    have e2 : 4 * a * J = 4 * (a * J) := Int.mul_assoc _ _ _
    omega
  obtain ⟨err, herr⟩ : ∃ err, err = cr + 4 * E + 28 * a + 15 * δ + 4 * (G * a) + 4 * (G * q) + 32 * q + 4 - 4 * ((k + l) * β) := ⟨_, rfl⟩
  rw [← herr] at s
  have xx : ∀ y, x * y ≤ b → 100000 * y ≤ b ∨ y ≤ 0 := fun y hy => by
    rcases (by omega : y ≤ 0 ∨ 0 ≤ y) with f | f
    · exact Or.inr f
    · exact Or.inl (Int.le_trans (Int.mul_le_mul_of_nonneg_right hx f) hy)
  have aJ := Int.mul_nonneg (by omega : 0 ≤ a) J0
  have small : 40 * err ≤ 3 * b := by
    have i1 := xx _ xδ
    have i2 := xx _ xc
    have i3 := xx _ xJ
    rw [herr]
    omega
  -- everything times `x`
  have NY := Int.mul_nonneg hN (Y0)
  have gY := Int.mul_nonneg g0 (Y0)
  have s2 : 4000 * P - 8000 * (δ * g) + N * Y + g * Y - 4000 * (N * Y) < 0 := by omega
  have s3 := Int.mul_lt_mul_of_pos_left s2 (by omega : 0 < x)
  have e2 : x * (4000 * P - 8000 * (δ * g) + N * Y + g * Y - 4000 * (N * Y)) = 4000 * (x * P) - 8000 * (x * δ * g) + x * (N * Y) + x * (g * Y) - 4000 * (x * (N * Y)) := by grind
  have e3 : N * ((x - 6) * Y) = x * (N * Y) - 6 * (N * Y) := by grind
  have s4 := Int.mul_le_mul_of_nonneg_right xδ g0
  have s5 := Int.mul_le_mul_of_nonneg_right r2 g0
  have s6 := Int.mul_le_mul_of_nonneg_right hx NY
  have s7 := Int.mul_le_mul_of_nonneg_right hx gY
  have e5 : 11 * b * g = 11 * (b * g) := Int.mul_assoc _ _ _
  have e6 : 40 * Y * g = 40 * (g * Y) := by grind
  rw [e2, Int.mul_zero] at s3
  rw [e3] at hP
  rw [e5, e6] at s5
  omega
/-- the last step of `third_num`; `P`, `X` are what the pairs of vertices cost -/
theorem third_lin {a b q δ cr P X x Y g G Q V : Int} (Y0 : 0 ≤ Y) (q0 : 0 ≤ q) (a0 : 1 ≤ a) (δ0 : 0 ≤ δ) (hx : 100000 ≤ x) (aY : 100 * (x * a) ≤ Y) (qa : q ≤ 2 * a) (xδ : x * δ ≤ b) (xc : x * cr ≤ b) (bY : b ≤ 4 * Y) (hg : 0 ≤ g ∧ g ≤ 11) (hG : 0 ≤ G ∧ G ≤ 8)
    (s : P + X - 6 * b - 2 * (g * δ) - 4 * (Q * Y) < cr + 28 * a + 15 * δ + 4 * (G * a) + 4 * (G * q) + 32 * q + 4) (hP : 2 * V * ((x - 6) * Y) ≤ x * P) :
    2 * (V * (x * Y)) + x * X - 6 * (x * b) - 4 * (Q * (x * Y)) ≤ (12 * V + 160) * Y := by
  have x0 : 0 < x := by omega
  have g1 := Int.mul_le_mul_of_nonneg_right hg.2 δ0
  have g2 := Int.mul_le_mul_of_nonneg_right hG.2 (by omega : 0 ≤ a)
  have g3 := Int.mul_le_mul_of_nonneg_right hG.2 q0
  have s1 := Int.mul_lt_mul_of_pos_left (by omega : P + X - 6 * b - 4 * (Q * Y) < cr + 188 * a + 37 * δ + 4) x0
  have s2 := Int.mul_le_mul_of_nonneg_left a0 (by omega : 0 ≤ x)
  have e1 : x * (P + X - 6 * b - 4 * (Q * Y)) = x * P + x * X - 6 * (x * b) - 4 * (Q * (x * Y)) := by grind
  have e2 : x * (cr + 188 * a + 37 * δ + 4) = x * cr + 188 * (x * a) + 37 * (x * δ) + 4 * x := by grind
  have e3 : 2 * V * ((x - 6) * Y) = 2 * (V * (x * Y)) - 12 * V * Y := by grind
  have e4 : (12 * V + 160) * Y = 12 * V * Y + 160 * Y := by grind
  rw [e1, e2] at s1
  rw [e3] at hP
  rw [e4]
  omega
/-- **The sizes in the formula with `i = 3`** need more crossings than the formula with `i = 2`, as long as `b / a²` is smaller than the bound. -/
theorem third_num {d : Nat} {μ τ β : Int} (t : Third d μ τ β) {T C W cr mx a b k l q δ P X Z x : Int} (hk : 0 ≤ k) (hl : 0 ≤ l) (hq : 0 ≤ q) (a0 : 1 ≤ a) (δ0 : 0 ≤ δ) (hx : 100000 ≤ x) (ax : 100 * x ≤ a) (bY : b ≤ 4 * (a * a))
    (m1 : T + 4 * ((a - 1) * (k * k + l * l)) - 4 * ((k + l) * b) - 4 * ((a - 1) * (k * pos (β - τ) + l * pos (β - μ))) + 4 * ((k + l) * β) + 4 * (k * l) + (P + X) ≤ 4 * C + cr + 4 * mx)
    (m2 : 4 * C + W < T) (m3 : 8 * (q * b) - 8 * ((a - 1) * (q * q)) + 4 * ((gap2 d 2 + gap1 d 2 : Nat) * ((a - 1) * q)) - 3 * (q * q) - 32 * q - 4 - 4 * (more d 2 * (a * a)) ≤ W)
    (quad : -(8 * a) ≤ 4 * (a * (k * k + l * l)) - 4 * ((k + l) * b) + 8 * (q * b) - 8 * (a * (q * q))) (h1 : 2 * (a * k) ≤ b + δ) (h2 : 2 * (a * l) ≤ b + δ) (h3 : b ≤ 2 * (a * q) + 2 * a)
    (near : Z ≤ q * q + 3 * δ + 4 * a) (hM : k * k + l * l - k * l ≤ Z) (hmx : 4 * mx ≤ Z + 0 * Z)
    (hP : 2 * vq μ τ β * ((x - 6) * (a * a)) ≤ x * P) (hX : 3 * b ≤ 5 * X + 5 ∨ Need d a X) (mar : 1000 * (a * a) ≤ x * (tn d * (a * a) - td d * b)) (qa : q ≤ 2 * a) (xδ : x * δ ≤ b) (xc : x * cr ≤ b) : False := by
  have s := far_sum (E := 0) (P := P + X) (u := pos (β - τ)) (u' := pos (β - μ)) (β := β) (T := T) (C := C) (cr := cr) (mx := mx) hk hl (pos_nonneg _) (pos_nonneg _) (by omega) (by omega) m2 m3 quad h1 h2 h3 near hM hmx
  have Y0 := Int.mul_pos (by omega : 0 < a) (by omega : 0 < a)
  have aY : 100 * (x * a) ≤ a * a := by have := Int.mul_le_mul_of_nonneg_right ax (by omega : 0 ≤ a); rw [Int.mul_assoc] at this; exact this
  have xa := Int.mul_le_mul_of_nonneg_left a0 (by omega : 0 ≤ x)
  have kl := Int.mul_nonneg (by omega : 0 ≤ k + l) (by unfold Third at t; omega : 0 ≤ β)
  have e0 : x * (tn d * (a * a) - td d * b) = tn d * (x * (a * a)) - td d * (x * b) := by grind
  rw [e0] at mar
  have lin := fun {g G Q V : Int} => third_lin (a := a) (b := b) (q := q) (δ := δ) (cr := cr) (P := P) (X := X) (x := x) (Y := a * a) (g := g) (G := G) (Q := Q) (V := V) (Int.le_of_lt Y0) hq a0 δ0 hx aY qa xδ xc bY
  unfold Need at hX
  generalize a * a = Y at *
  have ex : ∀ u v w : Int, u ≤ v * X + w → x * u ≤ v * (x * X) + x * w := fun u v w f => by
    have := Int.mul_le_mul_of_nonneg_left f (by omega : 0 ≤ x)
    have e : x * (v * X + w) = v * (x * X) + x * w := by grind
    omega
  have e1 : x * (3 * b) = 3 * (x * b) := Int.mul_left_comm _ _ _
  have e2 : ∀ u v : Int, x * (u * Y - v * a) = u * (x * Y) - v * (x * a) := fun u v => by grind
  have xY := Int.mul_nonneg (by omega : 0 ≤ x) (Int.le_of_lt Y0)
  rcases t with ⟨rfl, rfl, t⟩ | ⟨rfl, rfl, t⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · have v : vq μ τ 3 = 14 ∧ pos (3 - τ) + pos (3 - μ) = 9 := by rcases t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    rw [v.1] at hP
    rw [v.2] at s
    simp only [gap2, gap1, more, tn, td] at s mar
    have r := lin (g := 9) (G := 6) (Q := 3) (V := 14) (by decide) (by decide) (by omega) hP
    rcases hX with f | f
    · have := ex _ _ _ f; omega
    · have := ex (4 * Y - 52 * a) 3 0 (by have := f.1 rfl; omega)
      rw [e2] at this; omega
  · have v : vq μ τ 4 = 20 ∧ pos (4 - τ) + pos (4 - μ) = 11 := by rcases t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    rw [v.1] at hP
    rw [v.2] at s
    simp only [gap2, gap1, more, tn, td] at s mar
    have r := lin (g := 11) (G := 8) (Q := 5) (V := 20) (by decide) (by decide) (by omega) hP
    rcases hX with f | f
    · have := ex _ _ _ f; omega
    · have := ex (20 * Y - 212 * a) 11 0 (by have := f.2.1 rfl; omega)
      rw [e2] at this; omega
  · have v : vq (-1) (-1) 4 = 16 ∧ pos (4 - (-1)) + pos (4 - (-1)) = 10 := by decide
    rw [v.1] at hP
    rw [v.2] at s
    simp only [gap2, gap1, more, tn, td] at s mar
    have r := lin (g := 10) (G := 7) (Q := 4) (V := 16) (by decide) (by decide) (by omega) hP
    rcases hX with f | f
    · have := ex _ _ _ f; omega
    · have := ex (1 * Y - 14 * a) 1 0 (by have := f.2.2 rfl; omega)
      rw [e2] at this; omega
end BookCrossing.Stable
