import BookCrossing.Sharp.Combine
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
theorem few_ge {a b l r l' r' h0 h1 h2 e0 e1 e2 X Y s μ : Int} (hl : 0 ≤ l) (hl' : 0 ≤ l') (hr : 0 ≤ r) (hr' : 0 ≤ r') (s1 : l + r + 1 = b + h0) (s2 : l' + r' + 1 = a + e1)
    (e0' : -2 ≤ e0) (e1' : e1 ≤ 0) (h0' : h0 ≤ 0) (h2' : -2 ≤ h2) (hX : 2 * X ≤ s * l) (hY : 2 * Y ≤ s * l') (sa : s + 3 ≤ a) (sb : s + 3 ≤ b) (μa : μ ≤ a) (μb : μ ≤ b) (hs : 0 ≤ s) :
    (l = 0 ∧ l' = 0 ∧ corner a b h0 h1 e1 e2 ≤ few a b l r l' r' h0 h1 h2 e0 e1 e2 X Y) ∨ corner a b h0 h1 e1 e2 + (2 * μ - 2 * s - 6) ≤ few a b l r l' r' h0 h1 h2 e0 e1 e2 X Y := by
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
    have p := Int.mul_nonneg (by omega : 0 ≤ l' - 1) (by omega : 0 ≤ 2 * b - 3 - s)
    rw [Int.mul_zero] at hX
    grind
  · right
    subst g'
    have p := Int.mul_nonneg (by omega : 0 ≤ l - 1) (by omega : 0 ≤ 2 * a - 3 - s)
    rw [Int.mul_zero] at hY
    grind
  · right
    have p := Int.mul_nonneg (by omega : 0 ≤ l' - 1) (by omega : 0 ≤ b - 3 - s)
    have p' := Int.mul_nonneg (by omega : 0 ≤ l - 1) (by omega : 0 ≤ a - 3 - s)
    grind

/-- few wrong edges to the neighbours of the vertices on one side -/
theorem before_small {L X A l s : Int} (hL : 0 < L) (hl : 0 ≤ l) (h : L * X ≤ 2 * A * l) (hs : 4 * A ≤ s * L) : 2 * X ≤ s * l := by
  refine Int.le_of_mul_le_mul_left (a := L) ?_ hL
  have := Int.mul_le_mul_of_nonneg_right hs hl
  grind

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
theorem NearAny.xr_s (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (hb : 100 ≤ b) {s : Int} (hs : 4 * (a : Int) ≤ s * L) (q : Fin n) :
    2 * (su fun w => bi (LB D sb w q) * xr (gb sb) (ga sa) (off D sb sa) w) ≤ s * lf (LB D sb) q := by
  refine before_small (L := L) (by omega) (lf_nonneg q) ?_ hs
  refine (ord_b h.rb).before _ (fun w => su_nonneg fun _ => bi_nonneg _) (by omega) (by omega) (by omega : (4 : Int) ≤ b) (fun w g => h.right_b w g) (Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun w => su_le fun t => bi_le fun r => ?_) (by omega)) h.total') q (h.sb_L q)
  exact (Bool.and_eq_true_iff.1 r).2
theorem NearAny.xl_s (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (hb : 100 ≤ b) {s : Int} (hs : 4 * (a : Int) ≤ s * L) (q : Fin n) :
    2 * (su fun w => bi (LB D sb q w) * xl (gb sb) (ga sa) (off D sb sa) w) ≤ s * rg (LB D sb) q := by
  refine before_small (L := L) (by omega) (rg_nonneg q) ?_ hs
  refine (ord_b h.rb).rev.before _ (fun w => su_nonneg fun _ => bi_nonneg _) (by omega) (by omega) (by omega : (4 : Int) ≤ b) (fun w g => h.left_b w g) (Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun w => su_le fun t => bi_le fun r => ?_) (by omega)) h.total') q (h.sb_L q)
  exact (Bool.and_eq_true_iff.1 r).2
theorem NearAny.yr_s (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (ha : 100 ≤ a) {s : Int} (hs : 4 * (b : Int) ≤ s * L) (p : Fin m) :
    2 * (su fun t => bi (LA D sa t p) * yr (gb sb) (ga sa) (off D sb sa) t) ≤ s * lf (LA D sa) p := by
  refine before_small (L := L) (by omega) (lf_nonneg p) ?_ hs
  refine (ord_a h.ra).before _ (fun w => su_nonneg fun _ => bi_nonneg _) (by omega) (by omega) (by omega : (4 : Int) ≤ a) (fun w g => h.right_a w g) (Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun w => su_le fun t => bi_le fun r => ?_) (by omega)) h.total_a) p (h.sa_L p)
  exact (Bool.and_eq_true_iff.1 r).2
theorem NearAny.yl_s (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (ha : 100 ≤ a) {s : Int} (hs : 4 * (b : Int) ≤ s * L) (p : Fin m) :
    2 * (su fun t => bi (LA D sa p t) * yl (gb sb) (ga sa) (off D sb sa) t) ≤ s * rg (LA D sa) p := by
  refine before_small (L := L) (by omega) (rg_nonneg p) ?_ hs
  refine (ord_a h.ra).rev.before _ (fun w => su_nonneg fun _ => bi_nonneg _) (by omega) (by omega) (by omega : (4 : Int) ≤ a) (fun w g => h.left_a w g) (Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun w => su_le fun t => bi_le fun r => ?_) (by omega)) h.total_a) p (h.sa_L p)
  exact (Bool.and_eq_true_iff.1 r).2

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

/-- all numbers of missing vertices are at most 2 -/
theorem dev_two {n : Nat} {J : Fin n → Nat} (hJ : ∀ w, J w < 3) {b : Nat} (h : excess J b = 0) (hn : 3 * b ≤ n + 2) {j : Nat} (hj : j < 3) : -2 ≤ dev J b j := by
  have s := dev_sum hJ b
  have h0 := dev_neg h (by decide : 0 < 3)
  have h1 := dev_neg h (by decide : 1 < 3)
  have h2 := dev_neg h (by decide : 2 < 3)
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega

/-- **The value of a wrong edge with `f = 2`.** -/
theorem NearAny.GL_ge (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (ha : 100 ≤ a) (hb : 100 ≤ b) (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0)
    {s μ : Int} (hs : 0 ≤ s) (sa' : 4 * (a : Int) ≤ s * L) (sb' : 4 * (b : Int) ≤ s * L) (sa3 : s + 3 ≤ a) (sb3 : s + 3 ≤ b) (μa : μ ≤ a) (μb : μ ≤ b)
    (q : Fin n) (p : Fin m) (r : OL (gb sb) (ga sa) (off D sb sa) q p = true) :
    (lf (LB D sb) q = 0 ∧ lf (LA D sa) p = 0 ∧ corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 2)) ≤ GL a b D sb sa q p) ∨
      corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 2)) + (2 * μ - 2 * s - 6) ≤ GL a b D sb sa q p := by
  have jq := gb_lt sb q
  have s1 := (ord_b (D := D) h.rb).size q
  have s2 := (ord_a (D := D) h.ra).size p
  have ip : ga sa p = pl (gb sb q) 1 := ol_iff r
  rw [GL_eq ip]
  exact few_ge (lf_nonneg q) (lf_nonneg p) (rg_nonneg q) (rg_nonneg p) (by unfold dev; omega) (by rw [← ip]; unfold dev; omega) (dev_two h.ga_lt hX hm2 jq) (dev_neg hX (pl_lt _ _)) (dev_neg hY jq) (dev_two (gb_lt sb) hY hn2 (pl_lt _ _))
    (h.xr_s hL hb sa' q) (h.yr_s hL ha sb' p) sa3 sb3 μa μb hs
/-- **The value of a wrong edge with `f = 1`.** -/
theorem NearAny.GR_ge (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (ha : 100 ≤ a) (hb : 100 ≤ b) (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0)
    {s μ : Int} (hs : 0 ≤ s) (sa' : 4 * (a : Int) ≤ s * L) (sb' : 4 * (b : Int) ≤ s * L) (sa3 : s + 3 ≤ a) (sb3 : s + 3 ≤ b) (μa : μ ≤ a) (μb : μ ≤ b)
    (q : Fin n) (p : Fin m) (r : OR (gb sb) (ga sa) (off D sb sa) q p = true) :
    (rg (LB D sb) q = 0 ∧ rg (LA D sa) p = 0 ∧ corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 2)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (gb sb q)) ≤ GR a b D sb sa q p) ∨
      corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 2)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (gb sb q)) + (2 * μ - 2 * s - 6) ≤ GR a b D sb sa q p := by
  have jq := gb_lt sb q
  have s1 := (ord_b (D := D) h.rb).size q
  have s2 := (ord_a (D := D) h.ra).size p
  have ip : ga sa p = pl (gb sb q) 1 := or_iff r
  rw [GR_eq ip]
  exact few_ge (rg_nonneg q) (rg_nonneg p) (lf_nonneg q) (lf_nonneg p) (by unfold dev; omega) (by rw [← ip]; unfold dev; omega) (dev_two h.ga_lt hX hm2 (pl_lt _ _)) (dev_neg hX (pl_lt _ _)) (dev_neg hY jq) (dev_two (gb_lt sb) hY hn2 (pl_lt _ _))
    (h.xl_s hL hb sa' q) (h.yl_s hL ha sb' p) sa3 sb3 μa μb hs
end
end BookCrossing.Stable
