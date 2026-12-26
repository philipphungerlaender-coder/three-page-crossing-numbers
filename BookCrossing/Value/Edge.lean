import BookCrossing.Value.Star
/-!
# The value of one wrong edge between opposite groups

After the slack is subtracted, a wrong edge at the corner of its two groups has the value `cornerL` or `cornerR`, and every other edge is worth about `2 min (a, b)` more.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem edge_num {a b L K l r l' r' t0 t1 t2 u0 u1 u2 X Y : Int} (hK : 1 ≤ K) (hL : 100 * K ≤ L) (ha : 100 * K ≤ a) (hb : 100 * K ≤ b) (hl : 0 ≤ l) (hr : 0 ≤ r) (hl' : 0 ≤ l') (hr' : 0 ≤ r')
    (s : l + r + 1 = b - u0) (s' : l' + r' + 1 = a - t1) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y) (hX : L * X ≤ 2 * a * l) (hY : L * Y ≤ 2 * b * l') (ht0 : 0 ≤ t0 ∧ t0 ≤ 2) (hu2 : 0 ≤ u2 ∧ u2 ≤ 2) (ht1 : 0 ≤ t1) (hu0 : 0 ≤ u0) :
    a * (1 - u1) + b * (1 - t2) - 1 + u1 * t2 + u0 * t1 ≤ (b - u1) * (a - t2) - l * l' - r * r' + ((a - t0) * l - 2 * X) + ((b - u2) * l' - 2 * Y) - r * t1 - r' * u0 ∧
    (1 ≤ l + l' → ∀ g, g ≤ a → g ≤ b → K * (a * (1 - u1) + b * (1 - t2) - 1 + u1 * t2 + u0 * t1 + 2 * g) ≤ K * ((b - u1) * (a - t2) - l * l' - r * r' + ((a - t0) * l - 2 * X) + ((b - u2) * l' - 2 * Y) - r * t1 - r' * u0) + (a + b)) := by
  have er : r = b - u0 - 1 - l := by omega
  have er' : r' = a - t1 - 1 - l' := by omega
  have id : (b - u1) * (a - t2) - l * l' - r * r' + ((a - t0) * l - 2 * X) + ((b - u2) * l' - 2 * Y) - r * t1 - r' * u0 =
      a * (1 - u1) + b * (1 - t2) - 1 + u1 * t2 + u0 * t1 + (2 * (a * l) + 2 * (b * l') - 2 * (l * l') - (1 + t0) * l - (1 + u2) * l' - 2 * X - 2 * Y) := by rw [er, er']; grind
  rw [id]
  have x1 : 50 * (K * X) ≤ a * l := by have := Int.mul_le_mul_of_nonneg_right hL X0; grind
  have y1 : 50 * (K * Y) ≤ b * l' := by have := Int.mul_le_mul_of_nonneg_right hL Y0; grind
  have x2 : X ≤ K * X := by have := Int.mul_le_mul_of_nonneg_right hK X0; omega
  have y2 : Y ≤ K * Y := by have := Int.mul_le_mul_of_nonneg_right hK Y0; omega
  have p1 : 0 ≤ l * (a - 1 - l') := Int.mul_nonneg hl (by omega)
  have p2 : 0 ≤ l' * (b - 1 - l) := Int.mul_nonneg hl' (by omega)
  have p3 : 0 ≤ (2 - t0) * l := Int.mul_nonneg (by omega) hl
  have p4 : 0 ≤ (2 - u2) * l' := Int.mul_nonneg (by omega) hl'
  have p5 : 0 ≤ (a - 100) * l := Int.mul_nonneg (by omega) hl
  have p6 : 0 ≤ (b - 100) * l' := Int.mul_nonneg (by omega) hl'
  have q1 : l * (a - 1 - l') = a * l - l - l * l' := by grind
  have q2 : l' * (b - 1 - l) = b * l' - l' - l * l' := by grind
  have q3 : (2 - t0) * l = 3 * l - (1 + t0) * l := by grind
  have q4 : (2 - u2) * l' = 3 * l' - (1 + u2) * l' := by grind
  have q5 : (a - 100) * l = a * l - 100 * l := by grind
  have q6 : (b - 100) * l' = b * l' - 100 * l' := by grind
  rw [q1] at p1; rw [q2] at p2; rw [q3] at p3; rw [q4] at p4; rw [q5] at p5; rw [q6] at p6
  refine ⟨by omega, fun h1 g ga gb => ?_⟩
  -- the gain, without the factor `K`
  have w : a * l + b * l' - 2 * l - 2 * l' - 2 * X - 2 * Y ≤ 2 * (a * l) + 2 * (b * l') - 2 * (l * l') - (1 + t0) * l - (1 + u2) * l' - 2 * X - 2 * Y := by omega
  have key : K * (2 * g) ≤ K * (2 * (a * l) + 2 * (b * l') - 2 * (l * l') - (1 + t0) * l - (1 + u2) * l' - 2 * X - 2 * Y) + (a + b) := by
    have a1 : a ≤ K * a := by have := Int.mul_le_mul_of_nonneg_right hK (by omega : 0 ≤ a); omega
    have b1 : b ≤ K * b := by have := Int.mul_le_mul_of_nonneg_right hK (by omega : 0 ≤ b); omega
    have g1 := Int.mul_le_mul_of_nonneg_left ga (by omega : 0 ≤ K)
    have g2 := Int.mul_le_mul_of_nonneg_left gb (by omega : 0 ≤ K)
    rcases (by omega : l = 0 ∨ 1 ≤ l) with c | c
    · -- `l = 0`
      have X1 : K * X = 0 := by
        have := Int.mul_nonneg (by omega : 0 ≤ K) X0
        rw [c, Int.mul_zero] at x1; omega
      have h2 := Int.mul_nonneg (by omega : 0 ≤ l' - 1) (by omega : 0 ≤ 50 * (K * b) - b - 75 * K)
      have h3 := Int.mul_le_mul_of_nonneg_left (show 2 * (b * l') - 3 * l' - 2 * X - 2 * Y ≤ 2 * (a * l) + 2 * (b * l') - 2 * (l * l') - (1 + t0) * l - (1 + u2) * l' - 2 * X - 2 * Y by
        rw [c]; simp only [Int.zero_mul, Int.mul_zero]; omega) (by omega : 0 ≤ K)
      refine Int.le_trans ?_ (Int.add_le_add_right h3 _)
      grind
    · rcases (by omega : l' = 0 ∨ 1 ≤ l') with c' | c'
      · have Y1 : K * Y = 0 := by
          have := Int.mul_nonneg (by omega : 0 ≤ K) Y0
          rw [c', Int.mul_zero] at y1; omega
        have h2 := Int.mul_nonneg (by omega : 0 ≤ l - 1) (by omega : 0 ≤ 50 * (K * a) - a - 75 * K)
        have h3 := Int.mul_le_mul_of_nonneg_left (show 2 * (a * l) - 3 * l - 2 * X - 2 * Y ≤ 2 * (a * l) + 2 * (b * l') - 2 * (l * l') - (1 + t0) * l - (1 + u2) * l' - 2 * X - 2 * Y by
          rw [c']; simp only [Int.mul_zero]; omega) (by omega : 0 ≤ K)
        refine Int.le_trans ?_ (Int.add_le_add_right h3 _)
        grind
      · have h2 := Int.mul_nonneg (by omega : 0 ≤ l - 1) (by omega : 0 ≤ 25 * (K * a) - a - 50 * K)
        have h2' := Int.mul_nonneg (by omega : 0 ≤ l' - 1) (by omega : 0 ≤ 25 * (K * b) - b - 50 * K)
        have h3 := Int.mul_le_mul_of_nonneg_left w (by omega : 0 ≤ K)
        refine Int.le_trans ?_ (Int.add_le_add_right h3 _)
        grind
  have e : K * (a * (1 - u1) + b * (1 - t2) - 1 + u1 * t2 + u0 * t1 + 2 * g) = K * (a * (1 - u1) + b * (1 - t2) - 1 + u1 * t2 + u0 * t1) + K * (2 * g) := Int.mul_add _ _ _
  have e' := Int.mul_add K (a * (1 - u1) + b * (1 - t2) - 1 + u1 * t2 + u0 * t1) (2 * (a * l) + 2 * (b * l') - 2 * (l * l') - (1 + t0) * l - (1 + u2) * l' - 2 * X - 2 * Y)
  rw [e, e']
  omega

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
theorem NearAny.xr_L (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (hb : 100 ≤ b) (q : Fin n) :
    L * (su fun w => bi (LB D sb w q) * xr (gb sb) (ga sa) (off D sb sa) w) ≤ 2 * a * lf (LB D sb) q :=
  (ord_b h.rb).before _ (fun _ => su_nonneg fun _ => bi_nonneg _) (by omega) (by omega) (by omega : (4 : Int) ≤ b) (fun w g => h.right_b w g)
    (Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun w => su_le fun t => bi_le fun r => (Bool.and_eq_true_iff.1 r).2) (by omega)) h.total') q (h.sb_L q)
theorem NearAny.xl_L (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (hb : 100 ≤ b) (q : Fin n) :
    L * (su fun w => bi (LB D sb q w) * xl (gb sb) (ga sa) (off D sb sa) w) ≤ 2 * a * rg (LB D sb) q :=
  (ord_b h.rb).rev.before _ (fun _ => su_nonneg fun _ => bi_nonneg _) (by omega) (by omega) (by omega : (4 : Int) ≤ b) (fun w g => h.left_b w g)
    (Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun w => su_le fun t => bi_le fun r => (Bool.and_eq_true_iff.1 r).2) (by omega)) h.total') q (h.sb_L q)
theorem NearAny.yr_L (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (ha : 100 ≤ a) (p : Fin m) :
    L * (su fun t => bi (LA D sa t p) * yr (gb sb) (ga sa) (off D sb sa) t) ≤ 2 * b * lf (LA D sa) p :=
  (ord_a h.ra).before _ (fun _ => su_nonneg fun _ => bi_nonneg _) (by omega) (by omega) (by omega : (4 : Int) ≤ a) (fun w g => h.right_a w g)
    (Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun w => su_le fun t => bi_le fun r => (Bool.and_eq_true_iff.1 r).2) (by omega)) h.total_a) p (h.sa_L p)
theorem NearAny.yl_L (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (ha : 100 ≤ a) (p : Fin m) :
    L * (su fun t => bi (LA D sa p t) * yl (gb sb) (ga sa) (off D sb sa) t) ≤ 2 * b * rg (LA D sa) p :=
  (ord_a h.ra).rev.before _ (fun _ => su_nonneg fun _ => bi_nonneg _) (by omega) (by omega) (by omega : (4 : Int) ≤ a) (fun w g => h.left_a w g)
    (Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun w => su_le fun t => bi_le fun r => (Bool.and_eq_true_iff.1 r).2) (by omega)) h.total_a) p (h.sa_L p)

/-- value at the corner, for the two types -/
def cornerL (a b : Nat) (sb : Fin n → Nat) (sa : Fin m → Nat) (j : Nat) : Int :=
  a * (1 - sl (gb sb) b (pl j 1)) + b * (1 - sl (ga sa) a (pl j 2)) - 1 + sl (gb sb) b (pl j 1) * sl (ga sa) a (pl j 2) + sl (gb sb) b j * sl (ga sa) a (pl j 1)
def cornerR (a b : Nat) (sb : Fin n → Nat) (sa : Fin m → Nat) (j : Nat) : Int :=
  a * (1 - sl (gb sb) b (pl j 2)) + b * (1 - sl (ga sa) a j) - 1 + sl (gb sb) b (pl j 2) * sl (ga sa) a j + sl (gb sb) b j * sl (ga sa) a (pl j 1)
/-- value of an edge -/
def edgeL (a b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (q : Fin n) (p : Fin m) : Int :=
  HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) q p - rg (LB D sb) q * tb sb sa a q - rg (LA D sa) p * ta sb sa b p
def edgeR (a b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (q : Fin n) (p : Fin m) : Int :=
  HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) q p - lf (LB D sb) q * tb sb sa a q - lf (LA D sa) p * ta sb sa b p

theorem pl_pl {j : Nat} (hj : j < 3) : pl (pl j 1) 1 = pl j 2 ∧ pl (pl j 1) 2 = j := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> decide
theorem gs_sl {m : Nat} (I : Fin m → Nat) (a j : Nat) : gs I j = a - sl I a j := by unfold sl; omega

theorem sl_two {m a : Nat} {I : Fin m → Nat} (hI : ∀ s, I s < 3) (h : excess I a = 0) (hm2 : 3 * a ≤ m + 2) {j : Nat} (hj : j < 3) : 0 ≤ sl I a j ∧ sl I a j ≤ 2 := by
  have s := sl_sum hI a
  have h0 := sl_nonneg h (by decide : 0 < 3)
  have h1 := sl_nonneg h (by decide : 1 < 3)
  have h2 := sl_nonneg h (by decide : 2 < 3)
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega

theorem NearAny.VL_ge (h : NearAny L a b D sb sa) {K : Nat} (hK : 1 ≤ K) (hL : 1000 * K ≤ L) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (ha : 100 * K ≤ a) (hb : 100 * K ≤ b)
    (xa : excess (ga sa) a = 0) (xb : excess (gb sb) b = 0) {q : Fin n} {p : Fin m} (hO : ga sa p = pl (gb sb q) 1) :
    cornerL a b sb sa (gb sb q) ≤ edgeL a b D sb sa q p ∧ (1 ≤ lf (LB D sb) q + lf (LA D sa) p → ∀ g : Int, g ≤ a → g ≤ b → K * (cornerL a b sb sa (gb sb q) + 2 * g) ≤ K * edgeL a b D sb sa q p + (a + b)) := by
  have jq := gb_lt sb q
  have s1 := (ord_b (D := D) h.rb).size q
  have s2 := (ord_a (D := D) h.ra).size p
  have k := edge_num (a := a) (b := b) (L := L) (K := K) (l := lf (LB D sb) q) (r := rg (LB D sb) q) (l' := lf (LA D sa) p) (r' := rg (LA D sa) p)
    (t0 := sl (ga sa) a (gb sb q)) (t1 := sl (ga sa) a (pl (gb sb q) 1)) (t2 := sl (ga sa) a (pl (gb sb q) 2)) (u0 := sl (gb sb) b (gb sb q)) (u1 := sl (gb sb) b (pl (gb sb q) 1)) (u2 := sl (gb sb) b (pl (gb sb q) 2))
    (by omega) (by omega) (by omega) (by omega) (lf_nonneg q) (rg_nonneg q) (lf_nonneg p) (rg_nonneg p) (by rw [s1, gs_sl (gb sb) b]) (by rw [s2, hO, gs_sl (ga sa) a])
    (su_nonneg fun w => Int.mul_nonneg (bi_nonneg _) (su_nonneg fun _ => bi_nonneg _)) (su_nonneg fun w => Int.mul_nonneg (bi_nonneg _) (su_nonneg fun _ => bi_nonneg _)) (h.xr_L (by omega) (by omega) q) (h.yr_L (by omega) (by omega) p)
    (sl_two h.ga_lt xa hm2 jq) (sl_two (gb_lt sb) xb hn2 (pl_lt _ _)) (sl_two h.ga_lt xa hm2 (pl_lt _ _)).1 (sl_two (gb_lt sb) xb hn2 jq).1
  have e : edgeL a b D sb sa q p = (b - sl (gb sb) b (pl (gb sb q) 1)) * (a - sl (ga sa) a (pl (gb sb q) 2)) - lf (LB D sb) q * lf (LA D sa) p - rg (LB D sb) q * rg (LA D sa) p
      + ((a - sl (ga sa) a (gb sb q)) * lf (LB D sb) q - 2 * su fun w => bi (LB D sb w q) * xr (gb sb) (ga sa) (off D sb sa) w) + ((b - sl (gb sb) b (pl (gb sb q) 2)) * lf (LA D sa) p - 2 * su fun t => bi (LA D sa t p) * yr (gb sb) (ga sa) (off D sb sa) t)
      - rg (LB D sb) q * sl (ga sa) a (pl (gb sb q) 1) - rg (LA D sa) p * sl (gb sb) b (gb sb q) := by
    unfold edgeL HL tb ta
    rw [hO, (pl_pl jq).1, (pl_pl jq).2, gs_sl (gb sb) b, gs_sl (ga sa) a, gs_sl (ga sa) a, gs_sl (gb sb) b]
  rw [e]
  exact k
theorem NearAny.VR_ge (h : NearAny L a b D sb sa) {K : Nat} (hK : 1 ≤ K) (hL : 1000 * K ≤ L) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (ha : 100 * K ≤ a) (hb : 100 * K ≤ b)
    (xa : excess (ga sa) a = 0) (xb : excess (gb sb) b = 0) {q : Fin n} {p : Fin m} (hO : ga sa p = pl (gb sb q) 1) :
    cornerR a b sb sa (gb sb q) ≤ edgeR a b D sb sa q p ∧ (1 ≤ rg (LB D sb) q + rg (LA D sa) p → ∀ g : Int, g ≤ a → g ≤ b → K * (cornerR a b sb sa (gb sb q) + 2 * g) ≤ K * edgeR a b D sb sa q p + (a + b)) := by
  have jq := gb_lt sb q
  have s1 := (ord_b (D := D) h.rb).size q
  have s2 := (ord_a (D := D) h.ra).size p
  have k := edge_num (a := a) (b := b) (L := L) (K := K) (l := rg (LB D sb) q) (r := lf (LB D sb) q) (l' := rg (LA D sa) p) (r' := lf (LA D sa) p)
    (t0 := sl (ga sa) a (pl (gb sb q) 2)) (t1 := sl (ga sa) a (pl (gb sb q) 1)) (t2 := sl (ga sa) a (gb sb q)) (u0 := sl (gb sb) b (gb sb q)) (u1 := sl (gb sb) b (pl (gb sb q) 2)) (u2 := sl (gb sb) b (pl (gb sb q) 1))
    (by omega) (by omega) (by omega) (by omega) (rg_nonneg q) (lf_nonneg q) (rg_nonneg p) (lf_nonneg p) (by rw [Int.add_comm (rg _ q), s1, gs_sl (gb sb) b]) (by rw [Int.add_comm (rg _ p), s2, hO, gs_sl (ga sa) a])
    (su_nonneg fun w => Int.mul_nonneg (bi_nonneg _) (su_nonneg fun _ => bi_nonneg _)) (su_nonneg fun w => Int.mul_nonneg (bi_nonneg _) (su_nonneg fun _ => bi_nonneg _)) (h.xl_L (by omega) (by omega) q) (h.yl_L (by omega) (by omega) p)
    (sl_two h.ga_lt xa hm2 (pl_lt _ _)) (sl_two (gb_lt sb) xb hn2 (pl_lt _ _)) (sl_two h.ga_lt xa hm2 (pl_lt _ _)).1 (sl_two (gb_lt sb) xb hn2 jq).1
  have e : edgeR a b D sb sa q p = (b - sl (gb sb) b (pl (gb sb q) 2)) * (a - sl (ga sa) a (gb sb q)) - rg (LB D sb) q * rg (LA D sa) p - lf (LB D sb) q * lf (LA D sa) p
      + ((a - sl (ga sa) a (pl (gb sb q) 2)) * rg (LB D sb) q - 2 * su fun w => bi (LB D sb q w) * xl (gb sb) (ga sa) (off D sb sa) w) + ((b - sl (gb sb) b (pl (gb sb q) 1)) * rg (LA D sa) p - 2 * su fun t => bi (LA D sa p t) * yl (gb sb) (ga sa) (off D sb sa) t)
      - lf (LB D sb) q * sl (ga sa) a (pl (gb sb q) 1) - lf (LA D sa) p * sl (gb sb) b (gb sb q) := by
    unfold edgeR HR tb ta
    rw [hO, (pl_pl jq).2, gs_sl (gb sb) b, gs_sl (ga sa) a, gs_sl (ga sa) a, gs_sl (gb sb) b]
  rw [e]
  exact k
end
end BookCrossing.Stable
