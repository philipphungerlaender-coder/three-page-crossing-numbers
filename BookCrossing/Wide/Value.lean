import BookCrossing.Wide.Count
import BookCrossing.Lower.Reduce
/-!
# The values of the wrong edges if no group of the first part is too large

An edge between opposite groups has the value `-4 b + 4 (2 a - 1 - s) l`, up to a small error, if it ends at the first vertex of a group of the first part, two vertices are missing in the next group, and `l` vertices are before its other end.
All other edges have at least the value 0, up to the same error (`Close.wide_L`, `Close.wide_R`). `Close.wide_sum` adds the values.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- the error for one edge; `y` is the number of vertices of the second part in groups that are too large -/
def EW (a s' y : Int) : Int := 4 * (a * (2 * y + 1)) + 4 * (3 * y + 3 + s')
theorem wide_value {a b l r l' r' h0 h1 h2 e0 e1 e2 X Y s s' y : Int} (ha : 0 ≤ a) (hl : 0 ≤ l) (hl' : 0 ≤ l') (hr' : 0 ≤ r')
    (s1 : l + r + 1 = b + h0) (s2 : l' + r' + 1 = a + e1) (E0 : -2 ≤ e0 ∧ e0 ≤ 0) (E1 : -2 ≤ e1 ∧ e1 ≤ 0) (E2 : -2 ≤ e2 ∧ e2 ≤ 0) (es : -2 ≤ e0 + e1 + e2)
    (H0 : h0 ≤ y) (H1 : -(y + 2) ≤ h1 ∧ h1 ≤ y) (H2 : -(y + 2) ≤ h2) (hy : 0 ≤ y) (hs : 0 ≤ s') (hX : 2 * X ≤ s * l) (hY : 2 * Y ≤ s' * l') (sa : s + 2 ≤ a) (sb : s' + y + 2 ≤ b) :
    (e2 = -2 ∧ l' = 0 ∧ -(4 * b) - EW a s' y + 4 * (2 * a - 1 - s) * l ≤ valn a b l r l' r' h0 h1 h2 e0 e1 e2 X Y + 4 * (r' * l)) ∨
      -EW a s' y ≤ valn a b l r l' r' h0 h1 h2 e0 e1 e2 X Y + 4 * (r' * l) := by
  have p0 := pos_nonneg h0
  have p1 := le_pos h0
  have p2 : pos h0 ≤ y := by unfold pos; split <;> omega
  have k1 : a * (-(2 * y + 1)) ≤ a * (h1 + 1 - pos h0) := Int.mul_le_mul_of_nonneg_left (by omega) ha
  have k2 : -(2 * y) ≤ h1 * e2 := by
    have := Int.mul_nonneg (by omega : 0 ≤ y - h1) (by omega : 0 ≤ -e2)
    have := Int.mul_nonneg hy (by omega : 0 ≤ e2 + 2)
    grind
  have k3 : -1 ≤ (h0 - 1) - (e1 - 1) * (pos h0 - h0) := by
    have := Int.mul_nonneg (by omega : 0 ≤ -e1) (by omega : 0 ≤ pos h0 - h0)
    grind
  have k4 : l' * (b - y - 2 - s') ≤ l' * (b + h2 + (pos h0 - h0)) - 2 * Y := by
    have := Int.mul_nonneg hl' (by omega : 0 ≤ (b + h2 + (pos h0 - h0)) - (b - y - 2))
    grind
  have k5 : l * (a + e0 - e1 - s + r') ≤ l * (a + e0 + (0 - e1)) - 2 * X + r' * l := by grind
  have low : 4 * (b * (e2 + 1)) - 4 * (a * (2 * y + 1)) - 4 * (2 * y + 1) + 4 * (l * (a + e0 - e1 - s + r')) + 4 * (l' * (b - y - 2 - s')) ≤ valn a b l r l' r' h0 h1 h2 e0 e1 e2 X Y + 4 * (r' * l) := by
    rw [valn_eq s1 s2, pos_of_neg E1.2, Int.sub_zero]
    rw [Int.mul_neg] at k1
    have : (h0 - 1) * (0 - 1) = -(h0 - 1) := by grind
    omega
  refine (?_ : _ ∨ _)
  have q1 := Int.mul_nonneg hl' (by omega : 0 ≤ b - y - 2 - s')
  have q2 := Int.mul_nonneg hl (by omega : 0 ≤ a + e0 - e1 - s + r')
  unfold EW
  rcases (by omega : e2 = -2 ∨ -1 ≤ e2) with g | g
  · rcases (by omega : l' = 0 ∨ 1 ≤ l') with f | f
    · left
      refine ⟨g, f, ?_⟩
      have t1 : e0 = 0 := by omega
      have t2 : e1 = 0 := by omega
      have t3 : r' = a - 1 := by omega
      rw [t1, t2, t3, f, g] at low
      rw [t3, t1, t2, f, g]
      have : l * (a + 0 - 0 - s + (a - 1)) = (2 * a - 1 - s) * l := by grind
      have : 4 * (2 * a - 1 - s) * l = 4 * ((2 * a - 1 - s) * l) := Int.mul_assoc _ _ _
      omega
    · right
      have := Int.mul_le_mul_of_nonneg_right f (by omega : 0 ≤ b - y - 2 - s')
      rw [g] at low ⊢
      omega
  · right
    have := Int.mul_nonneg (by omega : 0 ≤ b) (by omega : 0 ≤ e2 + 1)
    omega

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- the value of a wrong edge with `f = 2` -/
theorem Close.wide_L (h : Close L a b D sb sa) (hL : 1000 ≤ L) (hm2 : 3 * a ≤ m + 2) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (ha : 100 ≤ a) (hb : 100 ≤ b) (hX : excess (ga sa) a = 0)
    {s s' : Int} (sa' : 4 * (a : Int) ≤ s * L) (sb' : 4 * (b : Int) ≤ s' * L) (sa3 : s + 2 ≤ a) (sb3 : s' + excess (gb sb) b + 2 ≤ b) (s0 : 0 ≤ s')
    {q : Fin n} {p : Fin m} (r : OL (gb sb) (ga sa) (off D sb sa) q p = true) :
    (dev (ga sa) a (pl (gb sb q) 2) = -2 ∧ lf (LA D sa) p = 0 ∧ -(4 * (b : Int)) - EW a s' (excess (gb sb) b) + 4 * (2 * a - 1 - s) * lf (LB D sb) q ≤ VL a b D sb sa q p + 4 * (rg (LA D sa) p * lf (LB D sb) q)) ∨
      -EW a s' (excess (gb sb) b) ≤ VL a b D sb sa q p + 4 * (rg (LA D sa) p * lf (LB D sb) q) := by
  have jq := gb_lt sb q
  have s1 := (ord_b (D := D) h.rb).size q
  have s2 := (ord_a (D := D) h.ra).size p
  have ip : ga sa p = pl (gb sb q) 1 := ol_iff r
  have d0 := dev_two h.ga_lt hX hm2 jq
  have d1 := dev_two h.ga_lt hX hm2 (pl_lt (gb sb q) 1)
  have d2 := dev_two h.ga_lt hX hm2 (pl_lt (gb sb q) 2)
  have f := fun j (hj : j < 3) => dev_le (gb_lt sb) hn hj
  rw [VL_eq ip]
  exact wide_value (by omega) (lf_nonneg q) (lf_nonneg p) (rg_nonneg p) (by unfold dev; omega) (by rw [← ip]; unfold dev; omega) ⟨d0, dev_neg hX jq⟩ ⟨d1, dev_neg hX (pl_lt _ _)⟩ ⟨d2, dev_neg hX (pl_lt _ _)⟩
    (by rw [rot3 (dev (ga sa) a) jq, dev_sum h.ga_lt a]; omega) (f _ jq).2 (by have := f _ (pl_lt (gb sb q) 1); omega) (by have := f _ (pl_lt (gb sb q) 2); omega) (excess_nonneg _ _) s0
    (before_small (by omega) (lf_nonneg q) (h.xr_before hL hb q).2 sa') (before_small (by omega) (lf_nonneg p) (h.yr_before hL ha p).2 sb') sa3 sb3
/-- the value of a wrong edge with `f = 1` -/
theorem Close.wide_R (h : Close L a b D sb sa) (hL : 1000 ≤ L) (hm2 : 3 * a ≤ m + 2) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (ha : 100 ≤ a) (hb : 100 ≤ b) (hX : excess (ga sa) a = 0)
    {s s' : Int} (sa' : 4 * (a : Int) ≤ s * L) (sb' : 4 * (b : Int) ≤ s' * L) (sa3 : s + 2 ≤ a) (sb3 : s' + excess (gb sb) b + 2 ≤ b) (s0 : 0 ≤ s')
    {q : Fin n} {p : Fin m} (r : OR (gb sb) (ga sa) (off D sb sa) q p = true) :
    (dev (ga sa) a (gb sb q) = -2 ∧ rg (LA D sa) p = 0 ∧ -(4 * (b : Int)) - EW a s' (excess (gb sb) b) + 4 * (2 * a - 1 - s) * rg (LB D sb) q ≤ VR a b D sb sa q p + 4 * (lf (LA D sa) p * rg (LB D sb) q)) ∨
      -EW a s' (excess (gb sb) b) ≤ VR a b D sb sa q p + 4 * (lf (LA D sa) p * rg (LB D sb) q) := by
  have jq := gb_lt sb q
  have s1 := (ord_b (D := D) h.rb).size q
  have s2 := (ord_a (D := D) h.ra).size p
  have ip : ga sa p = pl (gb sb q) 1 := or_iff r
  have d0 := dev_two h.ga_lt hX hm2 jq
  have d1 := dev_two h.ga_lt hX hm2 (pl_lt (gb sb q) 1)
  have d2 := dev_two h.ga_lt hX hm2 (pl_lt (gb sb q) 2)
  have f := fun j (hj : j < 3) => dev_le (gb_lt sb) hn hj
  rw [VR_eq ip]
  exact wide_value (by omega) (rg_nonneg q) (rg_nonneg p) (lf_nonneg p) (by unfold dev; omega) (by rw [← ip]; unfold dev; omega) ⟨d2, dev_neg hX (pl_lt _ _)⟩ ⟨d1, dev_neg hX (pl_lt _ _)⟩ ⟨d0, dev_neg hX jq⟩
    (by have := rot3 (dev (ga sa) a) jq; have := dev_sum h.ga_lt a; omega) (f _ jq).2 (by have := f _ (pl_lt (gb sb q) 2); omega) (by have := f _ (pl_lt (gb sb q) 1); omega) (excess_nonneg _ _) s0
    (before_small (by omega) (rg_nonneg q) (h.xl_before hL hb q).2 sa') (before_small (by omega) (rg_nonneg p) (h.yl_before hL ha p).2 sb') sa3 sb3
/-- two vertices are missing in at most one group -/
theorem dev_double {n : Nat} {J : Fin n → Nat} (hJ : ∀ w, J w < 3) {b : Nat} (h : excess J b = 0) (hn : 3 * b ≤ n + 2) : ∃ c, c < 3 ∧ ∀ j, j < 3 → dev J b j = -2 → j = c := by
  have s := dev_sum hJ b
  have d := fun j (hj : j < 3) => dev_neg h hj
  have d0 := d 0 (by decide)
  have d1 := d 1 (by decide)
  have d2 := d 2 (by decide)
  rcases (by omega : dev J b 0 = -2 ∨ dev J b 1 = -2 ∨ (dev J b 0 ≠ -2 ∧ dev J b 1 ≠ -2)) with g | g | g
  · refine ⟨0, by decide, fun j hj e => ?_⟩
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rfl
    · omega
    · omega
  · refine ⟨1, by decide, fun j hj e => ?_⟩
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · omega
    · rfl
    · omega
  · refine ⟨2, by decide, fun j hj e => ?_⟩
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact absurd e g.1
    · exact absurd e g.2
    · rfl
/-- **The sum of the values of all wrong edges**; `k` and `l` edges of the two types save crossings -/
theorem Close.wide_sum (h : Close L a b D sb sa) (hL : 1000 ≤ L) (hm2 : 3 * a ≤ m + 2) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (ha : 100 ≤ a) (hb : 100 ≤ b) (hX : excess (ga sa) a = 0)
    {s s' : Int} (sa' : 4 * (a : Int) ≤ s * L) (sb' : 4 * (b : Int) ≤ s' * L) (sa3 : s + 2 ≤ a) (sb3 : s' + excess (gb sb) b + 2 ≤ b) (s0 : 0 ≤ s') :
    ∃ k l : Nat, 2 * ((2 * a - 1 - s) * (k * k - k + (l * l - l))) - 4 * (b * (k + l)) - EW a s' (excess (gb sb) b) * MM D sb sa ≤
      (su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * (VL a b D sb sa q p + 4 * (rg (LA D sa) p * lf (LB D sb) q))) +
      (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * (VR a b D sb sa q p + 4 * (lf (LA D sa) p * rg (LB D sb) q))) := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  obtain ⟨c, hc, uc⟩ := dev_double h.ga_lt hX hm2
  have cM := ct_types (D := D) (sb := sb) (sa := sa)
  have t0 : 0 ≤ 4 * (2 * (a : Int) - 1 - s) := by omega
  obtain ⟨k, e1, hk, _, vL⟩ := corner_sum ob oa (OL (gb sb) (ga sa) (off D sb sa)) (fun q p => VL a b D sb sa q p + 4 * (rg (LA D sa) p * lf (LB D sb) q)) (pl c 1) (pl c 2)
    (V := -(4 * (b : Int)) - EW a s' (excess (gb sb) b)) (t := 4 * (2 * a - 1 - s)) (δ := -EW a s' (excess (gb sb) b)) t0 fun q p r => by
      rcases h.wide_L hL hm2 hn hn2 ha hb hX sa' sb' sa3 sb3 s0 r with g | g
      · have w := uc _ (pl_lt _ _) g.1
        have pp := pl_12 (gb_lt sb q)
        have ip : ga sa p = pl (gb sb q) 1 := ol_iff r
        refine Or.inl ⟨?_, ?_, g.2.1, g.2.2⟩
        · rw [← w]; exact pp.2.2.1.symm
        · rw [ip, ← w]; exact pp.2.2.2.symm
      · exact Or.inr g
  obtain ⟨l, e2, hl, _, vR⟩ := corner_sum ob.rev oa.rev (OR (gb sb) (ga sa) (off D sb sa)) (fun q p => VR a b D sb sa q p + 4 * (lf (LA D sa) p * rg (LB D sb) q)) c (pl c 1)
    (V := -(4 * (b : Int)) - EW a s' (excess (gb sb) b)) (t := 4 * (2 * a - 1 - s)) (δ := -EW a s' (excess (gb sb) b)) t0 fun q p r => by
      rcases h.wide_R hL hm2 hn hn2 ha hb hX sa' sb' sa3 sb3 s0 r with g | g
      · have w := uc _ (gb_lt sb q) g.1
        have ip : ga sa p = pl (gb sb q) 1 := or_iff r
        exact Or.inl ⟨w, by rw [ip, w], g.2.1, g.2.2⟩
      · exact Or.inr g
  refine ⟨k, l, ?_⟩
  rw [← cM, ← hk, ← hl]
  generalize EW a s' (excess (gb sb) b) = E at *
  generalize (su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * (VL a b D sb sa q p + 4 * (rg (LA D sa) p * lf (LB D sb) q))) = x1 at *
  generalize (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * (VR a b D sb sa q p + 4 * (lf (LA D sa) p * rg (LB D sb) q))) = x2 at *
  grind
end
end BookCrossing.Stable
