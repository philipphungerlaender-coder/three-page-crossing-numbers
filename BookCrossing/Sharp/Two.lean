import BookCrossing.Sharp.Finish
/-!
# The lower bound if at most one of the two numbers leaves the remainder 1 modulo 3
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem corner_eq (a b h0 h1 e1 e2 : Int) : corner a b h0 h1 e1 e2 = b * (e2 + 1) + a * (h1 + 1) + h1 * e2 + e1 * h0 - 1 := by unfold corner; grind
theorem mul_np {x y : Int} (hx : x ≤ 0) (hy : y ≤ 0) : 0 ≤ x * y := Int.mul_nonneg_of_nonpos_of_nonpos hx hy
/-- the value of a corner is large if no vertex is missing in the first group -/
theorem corner_far {a b h0 h1 e1 e2 : Int} (hb : 0 ≤ b) (h1' : h1 = 0) (h0' : h0 ≤ 0) (e1' : e1 ≤ 0) (e2' : -1 ≤ e2) : a - 1 ≤ corner a b h0 h1 e1 e2 := by
  rw [corner_eq, h1', Int.zero_mul]
  have p := Int.mul_nonneg hb (by omega : 0 ≤ e2 + 1)
  have q := mul_np e1' h0'
  omega
theorem corner_two {a b h0 h1 e1 e2 : Int} (h0' : h0 = 0) (h1' : h1 = -2) : corner a b h0 h1 e1 e2 = b * (e2 + 1) - a - 2 * e2 - 1 := by
  rw [corner_eq, h0', h1']; grind
theorem corner_one {a b h0 h1 e1 e2 : Int} (ha : 1 ≤ a) (hb : 1 ≤ b) (h1' : h1 ≤ 0) (h1'' : -1 ≤ h1) (h0' : h0 ≤ 0) (e1' : e1 ≤ 0) (e2' : -1 ≤ e2) (e2'' : e2 ≤ 0) : 0 ≤ corner a b h0 h1 e1 e2 := by
  rw [corner_eq]
  have q := mul_np e1' h0'
  rcases (by omega : h1 = 0 ∨ h1 = -1) with rfl | rfl <;> rcases (by omega : e2 = 0 ∨ e2 = -1) with rfl | rfl <;> omega
theorem corner_zero {a b h0 h1 e1 e2 μ : Int} (hμ : 0 ≤ μ) (ha : μ ≤ a) (hb : μ ≤ b) (h1' : h1 ≤ 0) (h1'' : -1 ≤ h1) (h0' : h0 ≤ 0) (e1' : e1 ≤ 0) (e2' : e2 = 0) : μ - 1 ≤ corner a b h0 h1 e1 e2 := by
  rw [corner_eq, e2']
  have q := mul_np e1' h0'
  rcases (by omega : h1 = 0 ∨ h1 = -1) with rfl | rfl <;> omega

/-- two vertices are missing: in different groups or in the same group -/
theorem dev_cases {n : Nat} {J : Fin n → Nat} (hJ : ∀ w, J w < 3) {b : Nat} (h : excess J b = 0) (hn : n + 2 = 3 * b) :
    (∀ j, j < 3 → -1 ≤ dev J b j) ∨ ∃ j, j < 3 ∧ dev J b j = -2 ∧ dev J b (pl j 1) = 0 ∧ dev J b (pl j 2) = 0 := by
  have s := dev_sum hJ b
  have h0 := dev_neg h (by decide : 0 < 3)
  have h1 := dev_neg h (by decide : 1 < 3)
  have h2 := dev_neg h (by decide : 2 < 3)
  by_cases k0 : dev J b 0 = -2
  · exact Or.inr ⟨0, by decide, k0, (by omega : dev J b 1 = 0), (by omega : dev J b 2 = 0)⟩
  · by_cases k1 : dev J b 1 = -2
    · exact Or.inr ⟨1, by decide, k1, (by omega : dev J b 2 = 0), (by omega : dev J b 0 = 0)⟩
    · by_cases k2 : dev J b 2 = -2
      · exact Or.inr ⟨2, by decide, k2, (by omega : dev J b 0 = 0), (by omega : dev J b 1 = 0)⟩
      · refine Or.inl fun j hj => ?_
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega
theorem dev_one {n : Nat} {J : Fin n → Nat} (hJ : ∀ w, J w < 3) {b : Nat} (h : excess J b = 0) (hn : 3 * b ≤ n + 1) {j : Nat} (hj : j < 3) : -1 ≤ dev J b j := by
  have s := dev_sum hJ b
  have h0 := dev_neg h (by decide : 0 < 3)
  have h1 := dev_neg h (by decide : 1 < 3)
  have h2 := dev_neg h (by decide : 2 < 3)
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega
theorem dev_none {n : Nat} {J : Fin n → Nat} (hJ : ∀ w, J w < 3) {b : Nat} (h : excess J b = 0) (hn : 3 * b = n) {j : Nat} (hj : j < 3) : dev J b j = 0 := by
  have s := dev_sum hJ b
  have h0 := dev_neg h (by decide : 0 < 3)
  have h1 := dev_neg h (by decide : 1 < 3)
  have h2 := dev_neg h (by decide : 2 < 3)
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega

/-- the constant for `C` wrong edges -/
def KC (C : Int) : Int := 24 * ((2 * C + 1) * (C * C)) + 4 * (C * C) + 8

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- **The lower bound for the remainders (0, 1) and (2, 1).** -/
theorem NearAny.two (h : NearAny L a b D sb sa) (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 1) (hn : n + 2 = 3 * b) (hL : 1000 ≤ L) (ha : 1000 ≤ a) (hb : 1000 ≤ b)
    (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0) {C s g : Int} (hM : MM D sb sa ≤ C) (hI : ∀ q p, IV D sb sa q p = false)
    (hs : 0 ≤ s) (sa' : 4 * (a : Int) ≤ s * L) (sb' : 4 * (b : Int) ≤ s * L) (sa3 : s + 3 ≤ a) (sb3 : s + 3 ≤ b)
    (k1 : KC C + 8 * s + 100 ≤ a) (k3 : KC C + 8 * s + 100 ≤ 2 * b - a)
    (hg : 0 ≤ g) (g0 : 2 * (a : Int) - 2 * b + 1 ≤ g) (g1 : 3 * a = m + 1 → 2 * (a : Int) - 3 ≤ g) :
    tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D + 4 * g := by
  have M0 : 0 ≤ MM D sb sa := su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
  have C0 := Int.mul_nonneg (by omega : 0 ≤ 2 * C + 1) (mul_self_nonneg C)
  have C1 := mul_self_nonneg C
  have ej := fun j (hj : j < 3) => dev_one h.ga_lt hX hm2 hj
  have ej' := fun j (hj : j < 3) => dev_neg hX hj
  have hj' := fun j (hj : j < 3) => dev_neg hY hj
  have h0 : (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) = 0 := by
    have k := sqd_small h.ga_lt (b := a) (by omega)
    rw [hX, Int.mul_zero, Int.mul_zero] at k
    rw [(by omega : sqd (ga sa) a - (3 * a - m) = 0), Int.zero_mul]
  unfold KC at k1 k3
  -- a bound for both numbers
  obtain ⟨μ, μa, μb, μ1⟩ : ∃ μ : Int, μ ≤ a ∧ μ ≤ b ∧ (μ = a ∨ μ = b) := by
    rcases Int.le_total (a : Int) b with r | r
    · exact ⟨a, Int.le_refl _, r, Or.inl rfl⟩
    · exact ⟨b, r, Int.le_refl _, Or.inr rfl⟩
  have eL := fun q p r => h.GL_ge hL (by omega) (by omega) (by omega) (by omega) hX hY hs sa' sb' sa3 sb3 μa μb q p r
  have eR := fun q p r => h.GR_ge hL (by omega) (by omega) (by omega) (by omega) hX hY hs sa' sb' sa3 sb3 μa μb q p r
  rcases dev_cases (gb_lt sb) hY hn with q1 | ⟨j, hj, q0, q1, q2⟩
  · -- the two missing vertices are in different groups
    by_cases hd : 3 * a = m + 1
    · -- all values are nonnegative
      have t := h.total_few (by omega) (by omega) hX hY hM hI
      have vL : 0 ≤ su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * GL a b D sb sa q p := su_nonneg fun q => su_nonneg fun p => by
        cases r : OL (gb sb) (ga sa) (off D sb sa) q p
        · rw [bi_false (p := false) rfl, Int.zero_mul]; exact Int.le_refl _
        · rw [bi_true (p := true) rfl, Int.one_mul]
          have k := corner_one (a := a) (b := b) (h0 := dev (gb sb) b (gb sb q)) (e1 := dev (ga sa) a (pl (gb sb q) 1)) (by omega) (by omega) (hj' _ (pl_lt (gb sb q) 1)) (q1 _ (pl_lt (gb sb q) 1)) (hj' _ (gb_lt sb q)) (ej' _ (pl_lt _ _)) (ej _ (pl_lt (gb sb q) 2)) (ej' _ (pl_lt (gb sb q) 2))
          rcases eL q p r with g | g <;> omega
      have vR : 0 ≤ su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * GR a b D sb sa q p := su_nonneg fun q => su_nonneg fun p => by
        cases r : OR (gb sb) (ga sa) (off D sb sa) q p
        · rw [bi_false (p := false) rfl, Int.zero_mul]; exact Int.le_refl _
        · rw [bi_true (p := true) rfl, Int.one_mul]
          have k := corner_one (a := a) (b := b) (h0 := dev (gb sb) b (gb sb q)) (e1 := dev (ga sa) a (pl (gb sb q) 1)) (by omega) (by omega) (hj' _ (pl_lt (gb sb q) 2)) (q1 _ (pl_lt (gb sb q) 2)) (hj' _ (gb_lt sb q)) (ej' _ (pl_lt _ _)) (ej _ (gb_lt sb q)) (ej' _ (gb_lt sb q))
          rcases eR q p r with g | g <;> omega
      have := g1 hd
      omega
    · -- all values are large
      have e0 := fun j (hj : j < 3) => dev_none h.ga_lt hX (by omega) hj
      refine h.finish hm (by omega) (by omega) (by omega) hL ha hb hX hY (V0 := 0) (δ := μ - 1) hM hI h0 (by decide : 0 < 3) (fun q p r => Or.inr ?_) (fun q p r => Or.inr ?_) (by omega) hg (by omega)
      · have k := corner_zero (a := a) (b := b) (h0 := dev (gb sb) b (gb sb q)) (e1 := dev (ga sa) a (pl (gb sb q) 1)) (by omega) μa μb (hj' _ (pl_lt (gb sb q) 1)) (q1 _ (pl_lt (gb sb q) 1)) (hj' _ (gb_lt sb q)) (ej' _ (pl_lt _ _)) (e0 _ (pl_lt (gb sb q) 2))
        rcases eL q p r with g | g <;> omega
      · have k := corner_zero (a := a) (b := b) (h0 := dev (gb sb) b (gb sb q)) (e1 := dev (ga sa) a (pl (gb sb q) 1)) (by omega) μa μb (hj' _ (pl_lt (gb sb q) 2)) (q1 _ (pl_lt (gb sb q) 2)) (hj' _ (gb_lt sb q)) (ej' _ (pl_lt _ _)) (e0 _ (gb_lt sb q))
        rcases eR q p r with g | g <;> omega
  · -- the two missing vertices are in the same group
    have pp := pl_12 hj
    have hj1 := pl_lt j 1
    have hj2 := pl_lt j 2
    -- the value of the two special edges
    obtain ⟨V0, hV⟩ : ∃ V0 : Int, V0 = b * (dev (ga sa) a (pl j 1) + 1) - a - 2 * dev (ga sa) a (pl j 1) - 1 := ⟨_, rfl⟩
    have hV' : V0 = b - a - 1 ∨ (3 * a = m + 1 ∧ V0 = 1 - a) := by
      have u1 := ej _ hj1
      have u2 := ej' _ hj1
      rcases (by omega : dev (ga sa) a (pl j 1) = 0 ∨ dev (ga sa) a (pl j 1) = -1) with r | r
      · left; rw [hV, r]; omega
      · right; refine ⟨?_, by rw [hV, r]; omega⟩
        by_cases hd : 3 * a = m + 1
        · exact hd
        · rw [dev_none h.ga_lt hX (by omega) hj1] at r; exact absurd r (by decide)
    have cL : ∀ q : Fin n, (gb sb q = pl j 2 ∧ corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 2)) = V0) ∨
        a - 1 ≤ corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 2)) := fun q => by
      have jq := gb_lt sb q
      rcases (by have : pl j 1 = (j + 1) % 3 := rfl; have : pl j 2 = (j + 2) % 3 := rfl; omega : gb sb q = j ∨ gb sb q = pl j 1 ∨ gb sb q = pl j 2) with r | r | r
      · right; rw [r]; exact corner_far (by omega) q1 (hj' _ hj) (ej' _ hj1) (ej _ hj2)
      · right; rw [r, pp.1, pp.2.1]; exact corner_far (by omega) q2 (hj' _ hj1) (ej' _ hj2) (ej _ hj)
      · left; refine ⟨r, ?_⟩; rw [r, pp.2.2.1, pp.2.2.2, corner_two q2 q0, hV]
    have cR : ∀ q : Fin n, (gb sb q = pl j 1 ∧ corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 2)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (gb sb q)) = V0) ∨
        a - 1 ≤ corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 2)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (gb sb q)) := fun q => by
      have jq := gb_lt sb q
      rcases (by have : pl j 1 = (j + 1) % 3 := rfl; have : pl j 2 = (j + 2) % 3 := rfl; omega : gb sb q = j ∨ gb sb q = pl j 1 ∨ gb sb q = pl j 2) with r | r | r
      · right; rw [r]; exact corner_far (by omega) q2 (hj' _ hj) (ej' _ hj1) (ej _ hj)
      · left; refine ⟨r, ?_⟩; rw [r, pp.2.1, corner_two q1 q0, hV]
      · right; rw [r, pp.2.2.2, pp.2.2.1]; exact corner_far (by omega) q1 (hj' _ hj2) (ej' _ hj) (ej _ hj2)
    -- the other wrong edges cost more
    obtain ⟨δ, d1, d2, d3⟩ : ∃ δ : Int, δ ≤ a - 1 ∧ δ ≤ V0 + (2 * μ - 2 * s - 6) ∧ (δ = a - 1 ∨ δ = V0 + (2 * μ - 2 * s - 6)) := by
      rcases Int.le_total (a - 1 : Int) (V0 + (2 * μ - 2 * s - 6)) with r | r
      · exact ⟨_, Int.le_refl _, r, Or.inl rfl⟩
      · exact ⟨_, r, Int.le_refl _, Or.inr rfl⟩
    refine h.finish hm (by omega) (by omega) (by omega) hL ha hb hX hY (V0 := V0) (δ := δ) hM hI h0 hj2 (fun q p r => ?_) (fun q p r => ?_) ?_ hg ?_
    · rcases eL q p r with g | g <;> rcases cL q with k | k
      · exact Or.inl ⟨⟨g.1, g.2.1, k.1⟩, by omega⟩
      · right; omega
      · right; omega
      · right; omega
    · rw [pp.2.2.2]
      rcases eR q p r with g | g <;> rcases cR q with k | k
      · exact Or.inl ⟨⟨g.1, g.2.1, k.1⟩, by omega⟩
      · right; omega
      · right; omega
      · right; omega
    · rcases hV' with r | r <;> rcases d3 with r' | r' <;> rcases μ1 with r'' | r'' <;> omega
    · rcases hV' with r | r
      · omega
      · have := g1 r.1; omega
end
end BookCrossing.Stable
