import BookCrossing.Sharp.Two
/-!
# The lower bound for the remainders (0, 1) and (2, 1), for all `b ≥ a`
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem few_ge_w {a b l r l' r' h0 h1 h2 e0 e1 e2 X Y s s' G : Int} (hl : 0 ≤ l) (hl' : 0 ≤ l') (hr : 0 ≤ r) (hr' : 0 ≤ r') (s1 : l + r + 1 = b + h0) (s2 : l' + r' + 1 = a + e1)
    (e0' : -2 ≤ e0) (e1' : e1 ≤ 0) (h0' : h0 ≤ 0) (h2' : -2 ≤ h2) (hX : 2 * X ≤ s * l) (hY : 2 * Y ≤ s' * l') (sa : s + 3 ≤ a) (sb : s' + 3 ≤ b) (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (g1 : G ≤ 2 * a - s - 3) (g2 : G ≤ 2 * b - s' - 3) (g3 : G ≤ a + b - s - s' - 6) :
    (l = 0 ∧ l' = 0 ∧ corner a b h0 h1 e1 e2 ≤ few a b l r l' r' h0 h1 h2 e0 e1 e2 X Y) ∨ corner a b h0 h1 e1 e2 + G ≤ few a b l r l' r' h0 h1 h2 e0 e1 e2 X Y := by
  rw [few_eq s1 s2]
  have t1 : l * (2 * a - 3) ≤ l * (2 * a + e0 - 1) := Int.mul_le_mul_of_nonneg_left (by omega) hl
  have t2 : l' * (2 * b - 3) ≤ l' * (2 * b + h2 - 1) := Int.mul_le_mul_of_nonneg_left (by omega) hl'
  have t3 : l * (2 * a - 3) = 2 * (l * a) - 3 * l := by grind
  have t4 : l' * (2 * b - 3) = 2 * (l' * b) - 3 * l' := by grind
  have t5 := Int.mul_nonneg hl (by omega : 0 ≤ a - l')
  have t6 := Int.mul_nonneg hl' (by omega : 0 ≤ b - l)
  have t7 : l * (a - l') = l * a - l * l' := Int.mul_sub _ _ _
  have t8 : l' * (b - l) = l' * b - l * l' := by grind
  rcases (by omega : l = 0 ∨ 1 ≤ l) with g | g <;> rcases (by omega : l' = 0 ∨ 1 ≤ l') with g' | g'
  · left
    subst g g'
    rw [Int.mul_zero] at hX hY
    exact ⟨rfl, rfl, by omega⟩
  · right
    subst g
    have p := Int.mul_nonneg (by omega : 0 ≤ l' - 1) (by omega : 0 ≤ 2 * b - 3 - s')
    rw [Int.mul_zero] at hX
    grind
  · right
    subst g'
    have p := Int.mul_nonneg (by omega : 0 ≤ l - 1) (by omega : 0 ≤ 2 * a - 3 - s)
    rw [Int.mul_zero] at hY
    grind
  · right
    have p := Int.mul_nonneg (by omega : 0 ≤ l' - 1) (by omega : 0 ≤ b - 3 - s')
    have p' := Int.mul_nonneg (by omega : 0 ≤ l - 1) (by omega : 0 ≤ a - 3 - s)
    grind

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
theorem NearAny.GL_ge_w (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (ha : 100 ≤ a) (hb : 100 ≤ b) (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0)
    {s s' G : Int} (hs : 0 ≤ s) (hs' : 0 ≤ s') (sa' : 4 * (a : Int) ≤ s * L) (sb' : 4 * (b : Int) ≤ s' * L) (sa3 : s + 3 ≤ a) (sb3 : s' + 3 ≤ b) (g1 : G ≤ 2 * a - s - 3) (g2 : G ≤ 2 * b - s' - 3) (g3 : G ≤ a + b - s - s' - 6)
    (q : Fin n) (p : Fin m) (r : OL (gb sb) (ga sa) (off D sb sa) q p = true) :
    (lf (LB D sb) q = 0 ∧ lf (LA D sa) p = 0 ∧ corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 2)) ≤ GL a b D sb sa q p) ∨
      corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 2)) + G ≤ GL a b D sb sa q p := by
  have jq := gb_lt sb q
  have s1 := (ord_b (D := D) h.rb).size q
  have s2 := (ord_a (D := D) h.ra).size p
  have ip : ga sa p = pl (gb sb q) 1 := ol_iff r
  rw [GL_eq ip]
  exact few_ge_w (lf_nonneg q) (lf_nonneg p) (rg_nonneg q) (rg_nonneg p) (by unfold dev; omega) (by rw [← ip]; unfold dev; omega) (dev_two h.ga_lt hX hm2 jq) (dev_neg hX (pl_lt _ _)) (dev_neg hY jq) (dev_two (gb_lt sb) hY hn2 (pl_lt _ _))
    (h.xr_s hL hb sa' q) (h.yr_s hL ha sb' p) sa3 sb3 hs hs' g1 g2 g3
theorem NearAny.GR_ge_w (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (ha : 100 ≤ a) (hb : 100 ≤ b) (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0)
    {s s' G : Int} (hs : 0 ≤ s) (hs' : 0 ≤ s') (sa' : 4 * (a : Int) ≤ s * L) (sb' : 4 * (b : Int) ≤ s' * L) (sa3 : s + 3 ≤ a) (sb3 : s' + 3 ≤ b) (g1 : G ≤ 2 * a - s - 3) (g2 : G ≤ 2 * b - s' - 3) (g3 : G ≤ a + b - s - s' - 6)
    (q : Fin n) (p : Fin m) (r : OR (gb sb) (ga sa) (off D sb sa) q p = true) :
    (rg (LB D sb) q = 0 ∧ rg (LA D sa) p = 0 ∧ corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 2)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (gb sb q)) ≤ GR a b D sb sa q p) ∨
      corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 2)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (gb sb q)) + G ≤ GR a b D sb sa q p := by
  have jq := gb_lt sb q
  have s1 := (ord_b (D := D) h.rb).size q
  have s2 := (ord_a (D := D) h.ra).size p
  have ip : ga sa p = pl (gb sb q) 1 := or_iff r
  rw [GR_eq ip]
  exact few_ge_w (rg_nonneg q) (rg_nonneg p) (lf_nonneg q) (lf_nonneg p) (by unfold dev; omega) (by rw [← ip]; unfold dev; omega) (dev_two h.ga_lt hX hm2 (pl_lt _ _)) (dev_neg hX (pl_lt _ _)) (dev_neg hY jq) (dev_two (gb_lt sb) hY hn2 (pl_lt _ _))
    (h.xl_s hL hb sa' q) (h.yl_s hL ha sb' p) sa3 sb3 hs hs' g1 g2 g3

/-- the lower bound for the remainders (0, 1) and (2, 1), if all edges that are not corners cost `G` more -/
theorem NearAny.two_core (h : NearAny L a b D sb sa) (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 1) (hn : n + 2 = 3 * b) (hL : 1000 ≤ L) (ha : 1000 ≤ a) (hb : 1000 ≤ b)
    (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0) {C G g : Int} (hM : MM D sb sa ≤ C) (hI : ∀ q p, IV D sb sa q p = false)
    (eL : ∀ q p, OL (gb sb) (ga sa) (off D sb sa) q p = true →
      (lf (LB D sb) q = 0 ∧ lf (LA D sa) p = 0 ∧ corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 2)) ≤ GL a b D sb sa q p) ∨
      corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 2)) + G ≤ GL a b D sb sa q p)
    (eR : ∀ q p, OR (gb sb) (ga sa) (off D sb sa) q p = true →
      (rg (LB D sb) q = 0 ∧ rg (LA D sa) p = 0 ∧ corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 2)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (gb sb q)) ≤ GR a b D sb sa q p) ∨
      corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 2)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (gb sb q)) + G ≤ GR a b D sb sa q p)
    (G0 : 0 ≤ G) (k1 : KC C ≤ 4 * (a - 1)) (k2 : KC C ≤ 4 * (b - 1)) (k3 : 3 * a = m + 1 → KC C ≤ 4 * (1 - a + G)) (k4 : KC C ≤ 4 * (b - a - 1 + G))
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
  unfold KC at k1 k2 k3 k4
  -- a bound for both numbers
  obtain ⟨μ, μa, μb, μ1⟩ : ∃ μ : Int, μ ≤ a ∧ μ ≤ b ∧ (μ = a ∨ μ = b) := by
    rcases Int.le_total (a : Int) b with r | r
    · exact ⟨a, Int.le_refl _, r, Or.inl rfl⟩
    · exact ⟨b, r, Int.le_refl _, Or.inr rfl⟩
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
    obtain ⟨δ, d1, d2, d3⟩ : ∃ δ : Int, δ ≤ a - 1 ∧ δ ≤ V0 + G ∧ (δ = a - 1 ∨ δ = V0 + G) := by
      rcases Int.le_total (a - 1 : Int) (V0 + G) with r | r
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
