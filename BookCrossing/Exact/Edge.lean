import BookCrossing.Exact.Total
/-!
# The value of an edge if there are few wrong edges

The value of the edge between two vertices at the ends of their groups is `corner`. All other wrong edges between opposite groups cost about `2 min(a, b)` more.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- the value of an edge between two vertices at the ends of their groups -/
def corner (a b h0 h1 e1 e2 : Int) : Int := b * (e2 + 1) + a * (h1 + 1) + h1 * e2 + (h0 - 1) + (e1 - 1) * h0
/-- the value of an edge as a number -/
def few (a b l r l' r' h0 h1 h2 e0 e1 e2 X Y : Int) : Int :=
  (b + h1) * (a + e2) - l * l' - r * r' + ((a + e0) * l - 2 * X) + ((b + h2) * l' - 2 * Y) - r * -e1 - r' * -h0
theorem few_eq {a b l r l' r' h0 h1 h2 e0 e1 e2 X Y : Int} (s1 : l + r + 1 = b + h0) (s2 : l' + r' + 1 = a + e1) :
    few a b l r l' r' h0 h1 h2 e0 e1 e2 X Y = corner a b h0 h1 e1 e2 + l * (2 * a + e0 - 1) + l' * (2 * b + h2 - 1) - 2 * (l * l') - 2 * X - 2 * Y := by
  have er : r = b + h0 - 1 - l := by omega
  have er' : r' = a + e1 - 1 - l' := by omega
  unfold few corner
  rw [er, er']; grind
/-- `G` is what an edge costs more if it is not the edge at the corner. -/
theorem few_ge {a b l r l' r' h0 h1 h2 e0 e1 e2 X Y s s' G : Int} (hl : 0 ≤ l) (hl' : 0 ≤ l') (hr : 0 ≤ r) (hr' : 0 ≤ r') (s1 : l + r + 1 = b + h0) (s2 : l' + r' + 1 = a + e1)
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

theorem GL_eq {q : Fin n} {p : Fin m} (ip : ga sa p = pl (gb sb q) 1) :
    GL a b D sb sa q p = few a b (lf (LB D sb) q) (rg (LB D sb) q) (lf (LA D sa) p) (rg (LA D sa) p) (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 1)) (dev (gb sb) b (pl (gb sb q) 2))
      (dev (ga sa) a (gb sb q)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 2))
      (su fun w => bi (LB D sb w q) * xr (gb sb) (ga sa) (off D sb sa) w) (su fun t => bi (LA D sa t p) * yr (gb sb) (ga sa) (off D sb sa) t) := by
  have pp := pl_12 (gb_lt sb q)
  unfold GL gval few HL
  dsimp only
  rw [ip, pp.1, pp.2.1]
  unfold dev
  simp only [add_sub_self]
theorem GR_eq {q : Fin n} {p : Fin m} (ip : ga sa p = pl (gb sb q) 1) :
    GR a b D sb sa q p = few a b (rg (LB D sb) q) (lf (LB D sb) q) (rg (LA D sa) p) (lf (LA D sa) p) (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 2)) (dev (gb sb) b (pl (gb sb q) 1))
      (dev (ga sa) a (pl (gb sb q) 2)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (gb sb q))
      (su fun w => bi (LB D sb q w) * xl (gb sb) (ga sa) (off D sb sa) w) (su fun t => bi (LA D sa p t) * yl (gb sb) (ga sa) (off D sb sa) t) := by
  have pp := pl_12 (gb_lt sb q)
  unfold GR gval few HR
  dsimp only
  rw [ip, pp.2.1]
  unfold dev
  simp only [add_sub_self]
  rfl

/-- **The value of a wrong edge with `f = 2`.** The parameters `s` and `s'` measure the influence of the wrong edges to neighbouring groups. -/
theorem Close.GL_ge (h : Close L a b D sb sa) (hL : 1000 ≤ L) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (ha : 100 ≤ a) (hb : 100 ≤ b) (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0)
    {s s' G : Int} (hs : 0 ≤ s) (hs' : 0 ≤ s') (sa' : 4 * (a : Int) ≤ s * L) (sb' : 4 * (b : Int) ≤ s' * L) (sa3 : s + 3 ≤ a) (sb3 : s' + 3 ≤ b) (g1 : G ≤ 2 * a - s - 3) (g2 : G ≤ 2 * b - s' - 3) (g3 : G ≤ a + b - s - s' - 6)
    (q : Fin n) (p : Fin m) (r : OL (gb sb) (ga sa) (off D sb sa) q p = true) :
    (lf (LB D sb) q = 0 ∧ lf (LA D sa) p = 0 ∧ corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 2)) ≤ GL a b D sb sa q p) ∨
      corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 2)) + G ≤ GL a b D sb sa q p := by
  have jq := gb_lt sb q
  have s1 := (ord_b (D := D) h.rb).size q
  have s2 := (ord_a (D := D) h.ra).size p
  have ip : ga sa p = pl (gb sb q) 1 := ol_iff r
  rw [GL_eq ip]
  exact few_ge (lf_nonneg q) (lf_nonneg p) (rg_nonneg q) (rg_nonneg p) (by unfold dev; omega) (by rw [← ip]; unfold dev; omega) (dev_two h.ga_lt hX hm2 jq) (dev_neg hX (pl_lt _ _)) (dev_neg hY jq) (dev_two (gb_lt sb) hY hn2 (pl_lt _ _))
    (before_small (by omega) (lf_nonneg q) (h.xr_before hL hb q).2 sa') (before_small (by omega) (lf_nonneg p) (h.yr_before hL ha p).2 sb') sa3 sb3 hs hs' g1 g2 g3
/-- **The value of a wrong edge with `f = 1`.** -/
theorem Close.GR_ge (h : Close L a b D sb sa) (hL : 1000 ≤ L) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (ha : 100 ≤ a) (hb : 100 ≤ b) (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0)
    {s s' G : Int} (hs : 0 ≤ s) (hs' : 0 ≤ s') (sa' : 4 * (a : Int) ≤ s * L) (sb' : 4 * (b : Int) ≤ s' * L) (sa3 : s + 3 ≤ a) (sb3 : s' + 3 ≤ b) (g1 : G ≤ 2 * a - s - 3) (g2 : G ≤ 2 * b - s' - 3) (g3 : G ≤ a + b - s - s' - 6)
    (q : Fin n) (p : Fin m) (r : OR (gb sb) (ga sa) (off D sb sa) q p = true) :
    (rg (LB D sb) q = 0 ∧ rg (LA D sa) p = 0 ∧ corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 2)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (gb sb q)) ≤ GR a b D sb sa q p) ∨
      corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 2)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (gb sb q)) + G ≤ GR a b D sb sa q p := by
  have jq := gb_lt sb q
  have s1 := (ord_b (D := D) h.rb).size q
  have s2 := (ord_a (D := D) h.ra).size p
  have ip : ga sa p = pl (gb sb q) 1 := or_iff r
  rw [GR_eq ip]
  exact few_ge (rg_nonneg q) (rg_nonneg p) (lf_nonneg q) (lf_nonneg p) (by unfold dev; omega) (by rw [← ip]; unfold dev; omega) (dev_two h.ga_lt hX hm2 (pl_lt _ _)) (dev_neg hX (pl_lt _ _)) (dev_neg hY jq) (dev_two (gb_lt sb) hY hn2 (pl_lt _ _))
    (before_small (by omega) (rg_nonneg q) (h.xl_before hL hb q).2 sa') (before_small (by omega) (rg_nonneg p) (h.yl_before hL ha p).2 sb') sa3 sb3 hs hs' g1 g2 g3
end
end BookCrossing.Stable
