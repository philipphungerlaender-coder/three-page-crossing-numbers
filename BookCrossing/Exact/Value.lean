import BookCrossing.Exact.Pairs
/-!
# The value of a wrong edge up to the size of a group

If at most two vertices are missing in both parts, a wrong edge between opposite groups has at least the value `-5 (a + b)`, up to the loss because of groups of a wrong size. If at most one vertex is missing in the first part, it is at least `-5 a`, however large `b` is.
Both cases are treated together: `δ` is 1 or 0, and at most `1 + δ` vertices are missing in the first part.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem coarse_sum {A B C G H P Q R ay bx xy al bl lx ly l l' x y a b' X Y : Int} (c : -(2 * P + 2 * xy + (y + 2) + 1) ≤ C) (t1 : Q - 2 * bx ≤ A) (t2 : R - 2 * ay ≤ B)
    (t3 : al - lx - 2 * l ≤ G) (t4 : bl - ly - 2 * l' ≤ H) (t5 : 100 * lx ≤ al) (t6 : 100 * ly ≤ bl) (t7 : 1000 * l ≤ al) (t8 : 1000 * l' ≤ bl) (hX : 100 * X ≤ al) (hY : 100 * Y ≤ bl)
    (u1 : 100 * xy ≤ bx) (u2 : 1000 * x ≤ bx) (u3 : 1000 * y ≤ ay) (u4 : P ≤ xy + 2 * x + 2 * y + 4) (w1 : -a ≤ R) (w2 : -b' ≤ Q) (q1 : 0 ≤ ay) (q2 : 0 ≤ bx) (al0 : 0 ≤ al) (bl0 : 0 ≤ bl)
    (ha : 1000 ≤ a) (hb : 0 ≤ b') :
    3 * al + 3 * bl - 5 * (a + b') - 20 * (ay + bx) ≤ 4 * A + 4 * B + 4 * C + 4 * G + 4 * H - 8 * X - 8 * Y := by
  have s1 : -(ay + bx + a) ≤ 10 * C := by
    clear t1 t2 t3 t4 t5 t6 t7 t8 hX hY w1 w2 al0 bl0 hb
    omega
  have s2 : 9 * al ≤ 10 * G := by clear c t1 t2 t4 t6 t8 hY u1 u2 u3 u4 w1 w2; omega
  have s3 : 9 * bl ≤ 10 * H := by clear c t1 t2 t3 t5 t7 hX u1 u2 u3 u4 w1 w2; omega
  have s4 : -(2 * (ay + bx)) - a - b' ≤ A + B := by clear c t3 t4 t5 t6 t7 t8 hX hY u1 u2 u3 u4; omega
  clear c t1 t2 t3 t4 t5 t6 t7 t8 u1 u2 u3 u4 w1 w2
  omega

/-- the value of an edge as a number -/
def valn (a b l r l' r' h0 h1 h2 e0 e1 e2 X Y : Int) : Int :=
  4 * ((b + h1) * (a + e2) - l * l' - r * r' + ((a + e0) * l - 2 * X) + ((b + h2) * l' - 2 * Y)) - 4 * (r * l') - 4 * (r' * l) - 4 * (r * pos (-e1)) - 4 * (r' * pos (-h0))
theorem valn_eq {a b l r l' r' h0 h1 h2 e0 e1 e2 X Y : Int} (s : l + r + 1 = b + h0) (s' : l' + r' + 1 = a + e1) :
    valn a b l r l' r' h0 h1 h2 e0 e1 e2 X Y = 4 * (b * (e2 + 1 - pos e1) + a * (h1 + 1 - pos h0) + h1 * e2 - (h0 - 1) * (pos e1 - 1) - (e1 - 1) * (pos h0 - h0)
      + l * (a + e0 + (pos e1 - e1)) + l' * (b + h2 + (pos h0 - h0)) - 2 * X - 2 * Y) := by
  unfold valn
  rw [pos_neg, pos_neg]
  have er : r = b + h0 - 1 - l := by omega
  have er' : r' = a + e1 - 1 - l' := by omega
  rw [er, er']; grind
/-- lower bound for the terms without the numbers `a` and `b` -/
theorem class_const {h0 h1 e1 e2 x1 y0 x' y' x y : Int} (E1 : -x' ≤ e1 ∧ e1 ≤ x) (E2 : -x' ≤ e2 ∧ e2 ≤ x) (H0 : -y' ≤ h0 ∧ h0 ≤ y) (H1 : -y' ≤ h1 ∧ h1 ≤ y) (X1 : 0 ≤ x1 ∧ x1 ≤ x) (Y0 : 0 ≤ y0 ∧ y0 ≤ y) (hy : h0 ≤ y0) (hx' : x ≤ x') (hy' : y ≤ y') :
    -(2 * (x' * y') + 2 * (x * y) + y' + 1) ≤ h1 * e2 - (h0 - 1) * (x1 - 1) - (e1 - 1) * (y0 - h0) := by
  have p1 := Int.mul_nonneg (by omega : 0 ≤ y' + h1) (by omega : 0 ≤ x' + e2)
  have p2 := Int.mul_nonneg (by omega : 0 ≤ y' - h1) (by omega : 0 ≤ x' - e2)
  have p3 := Int.mul_nonneg X1.1 (by omega : 0 ≤ y - h0)
  have p4 := Int.mul_nonneg (by omega : 0 ≤ y) (by omega : 0 ≤ x - x1)
  have p5 := Int.mul_nonneg Y0.1 (by omega : 0 ≤ x - e1)
  have p6 := Int.mul_nonneg (by omega : 0 ≤ x) (by omega : 0 ≤ y - y0)
  have p7 := Int.mul_nonneg (by omega : 0 ≤ x' + e1) (by omega : 0 ≤ y' + h0)
  have p8 := Int.mul_nonneg (by omega : 0 ≤ x' - e1) (by omega : 0 ≤ y' - h0)
  have t1 : -(2 * (x' * y')) ≤ 2 * (h1 * e2) := by grind
  have t2 : -(x * y) ≤ -(h0 * x1) := by grind
  have t3 : -(x * y) ≤ -(e1 * y0) := by grind
  have t4 : -(2 * (x' * y')) ≤ 2 * (e1 * h0) := by grind
  have id : h1 * e2 - (h0 - 1) * (x1 - 1) - (e1 - 1) * (y0 - h0) = h1 * e2 - h0 * x1 - e1 * y0 + e1 * h0 + x1 - 1 + y0 := by grind
  rw [id]; omega

/-- the value of an edge between opposite groups, up to terms of the size of a group -/
theorem coarse_value {a b l r l' r' h0 h1 h2 e0 e1 e2 X Y d d' x y δ : Int} (ha : 1000 ≤ a) (hb : 1000 ≤ b) (hl : 0 ≤ l) (hl' : 0 ≤ l')
    (s : l + r + 1 = b + h0) (s' : l' + r' + 1 = a + e1) (hX : 100 * X ≤ a * l) (hY : 100 * Y ≤ b * l')
    (e : e0 + e1 + e2 = -d) (h : h0 + h1 + h2 = -d') (hx : x = pos e0 + pos e1 + pos e2) (hy : y = pos h0 + pos h1 + pos h2) (hxa : 100 * x ≤ a) (hyb : 100 * y ≤ b)
    (hδ : 0 ≤ δ ∧ δ ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1 + δ) (hd' : 0 ≤ d' ∧ d' ≤ 2) :
    3 * (a * l) + 3 * (b * l') - 5 * (a + b * δ) - 20 * (a * y + b * x) ≤ valn a b l r l' r' h0 h1 h2 e0 e1 e2 X Y := by
  rw [valn_eq s s']
  have e0' := pos_nonneg e0
  have e1' := pos_nonneg e1
  have e2' := pos_nonneg e2
  have h0' := pos_nonneg h0
  have h1' := pos_nonneg h1
  have h2' := pos_nonneg h2
  have e0'' := le_pos e0
  have e1'' := le_pos e1
  have e2'' := le_pos e2
  have h0'' := le_pos h0
  have h1'' := le_pos h1
  have h2'' := le_pos h2
  have hx0 : 0 ≤ x := by omega
  have hy0 : 0 ≤ y := by omega
  have E0 : -(x + 2) ≤ e0 := by omega
  have E1 : -(x + 2) ≤ e1 ∧ e1 ≤ x := by omega
  have E2' : -(x + 1 + δ) ≤ e2 := by omega
  have E2 : -(x + 2) ≤ e2 ∧ e2 ≤ x := by omega
  have H0 : -(y + 2) ≤ h0 ∧ h0 ≤ y := by omega
  have H1 : -(y + 2) ≤ h1 ∧ h1 ≤ y := by omega
  have H2 : -(y + 2) ≤ h2 := by omega
  have X1 : 0 ≤ pos e1 ∧ pos e1 ≤ x := by omega
  have Y0 : 0 ≤ pos h0 ∧ pos h0 ≤ y := by omega
  clear hx hy e h e0' e1' e2' h0' h1' h2' e0'' e2'' h1'' h2'' hd hd' s s'
  generalize pos e1 = x1 at *
  generalize pos h0 = y0 at *
  have c := class_const E1 E2 H0 H1 X1 Y0 h0'' (by omega) (by omega)
  have t1 : -(b * δ) - 2 * (b * x) ≤ b * (e2 + 1 - x1) := by
    have p1 := Int.mul_nonneg (by omega : 0 ≤ b) (by omega : 0 ≤ (e2 + 1 - x1) - (-δ - 2 * x)); grind
  have t2 : a * (-1) - 2 * (a * y) ≤ a * (h1 + 1 - y0) := by
    have p1 := Int.mul_nonneg (by omega : 0 ≤ a) (by omega : 0 ≤ (h1 + 1 - y0) - (-1 - 2 * y)); grind
  have t3 : a * l - l * x - 2 * l ≤ l * (a + e0 + (x1 - e1)) := by
    have p1 := Int.mul_nonneg hl (by omega : 0 ≤ (a + e0 + (x1 - e1)) - (a - x - 2)); grind
  have t4 : b * l' - l' * y - 2 * l' ≤ l' * (b + h2 + (y0 - h0)) := by
    have p1 := Int.mul_nonneg hl' (by omega : 0 ≤ (b + h2 + (y0 - h0)) - (b - y - 2)); grind
  have t5 : 100 * (l * x) ≤ a * l := by
    have p1 := Int.mul_le_mul_of_nonneg_left hxa hl; grind
  have t6 : 100 * (l' * y) ≤ b * l' := by
    have p1 := Int.mul_le_mul_of_nonneg_left hyb hl'; grind
  have t7 : 1000 * l ≤ a * l := Int.mul_le_mul_of_nonneg_right ha hl
  have t8 : 1000 * l' ≤ b * l' := Int.mul_le_mul_of_nonneg_right hb hl'
  have u1 : 100 * (x * y) ≤ b * x := by
    have p1 := Int.mul_le_mul_of_nonneg_left hyb hx0; grind
  have u2 : 1000 * x ≤ b * x := Int.mul_le_mul_of_nonneg_right hb hx0
  have u3 : 1000 * y ≤ a * y := Int.mul_le_mul_of_nonneg_right ha hy0
  have u4 : (x + 2) * (y + 2) ≤ x * y + 2 * x + 2 * y + 4 := by grind
  have al : 0 ≤ a * l := Int.mul_nonneg (by omega) hl
  have bl : 0 ≤ b * l' := Int.mul_nonneg (by omega) hl'
  have q1 := Int.mul_nonneg (by omega : 0 ≤ a) hy0
  have q2 := Int.mul_nonneg (by omega : 0 ≤ b) hx0
  have hV : ∀ A B C E F G H : Int, 4 * (A + B + C - E - F + G + H - 2 * X - 2 * Y) = 4 * A + 4 * B + 4 * (C - E - F) + 4 * G + 4 * H - 8 * X - 8 * Y := by intros; omega
  rw [hV]
  exact coarse_sum c t1 t2 t3 t4 t5 t6 t7 t8 hX hY u1 u2 u3 u4 (by omega) (Int.le_refl _) q1 q2 al bl ha (Int.mul_nonneg (by omega) hδ.1)

/-- an edge near the corners, or one with the weight of one of its ends -/
theorem coarse_class {a b l l' S K V κ κ' : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hSa : S ≤ κ * a) (hSb : S ≤ κ' * b) (hl : 0 ≤ l) (hl' : 0 ≤ l')
    (hV : 3 * (a * l) + 3 * (b * l') - 5 * S - K ≤ V) : ((l ≤ 5 * κ ∧ l' ≤ 5 * κ') ∧ 0 ≤ V + 5 * S + K) ∨ a * (l + 1) - K ≤ V ∨ b * (l' + 1) - K ≤ V := by
  have al : 0 ≤ a * l := Int.mul_nonneg ha hl
  have bl : 0 ≤ b * l' := Int.mul_nonneg hb hl'
  have a1 : a * (l + 1) = a * l + a := by grind
  have a2 : b * (l' + 1) = b * l' + b := by grind
  rw [a1, a2]
  rcases (by omega : l ≤ 5 * κ ∨ 5 * κ + 1 ≤ l) with g | g
  · rcases (by omega : l' ≤ 5 * κ' ∨ 5 * κ' + 1 ≤ l') with g' | g'
    · exact Or.inl ⟨⟨g, g'⟩, by omega⟩
    · right; right
      have := Int.mul_le_mul_of_nonneg_left g' hb
      have e : b * (5 * κ' + 1) = 5 * (κ' * b) + b := by grind
      omega
  · right; left
    have := Int.mul_le_mul_of_nonneg_left g ha
    have e : a * (5 * κ + 1) = 5 * (κ * a) + a := by grind
    omega

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {δ : Int}
/-- the loss for one edge because of groups of a wrong size -/
def lossFull (a b : Nat) (sb : Fin n → Nat) (sa : Fin m → Nat) : Int := 20 * (a * excess (gb sb) b + b * excess (ga sa) a)
theorem VL_eq {q : Fin n} {p : Fin m} (ip : ga sa p = pl (gb sb q) 1) :
    VL a b D sb sa q p = valn a b (lf (LB D sb) q) (rg (LB D sb) q) (lf (LA D sa) p) (rg (LA D sa) p) (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 1)) (dev (gb sb) b (pl (gb sb q) 2))
      (dev (ga sa) a (gb sb q)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 2))
      (su fun w => bi (LB D sb w q) * xr (gb sb) (ga sa) (off D sb sa) w) (su fun t => bi (LA D sa t p) * yr (gb sb) (ga sa) (off D sb sa) t) := by
  have pp := pl_12 (gb_lt sb q)
  unfold VL edgeVal valn HL
  dsimp only
  rw [ip, pp.1, pp.2.1]
  unfold dev
  simp only [add_sub_self]
theorem VR_eq {q : Fin n} {p : Fin m} (ip : ga sa p = pl (gb sb q) 1) :
    VR a b D sb sa q p = valn a b (rg (LB D sb) q) (lf (LB D sb) q) (rg (LA D sa) p) (lf (LA D sa) p) (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 2)) (dev (gb sb) b (pl (gb sb q) 1))
      (dev (ga sa) a (pl (gb sb q) 2)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (gb sb q))
      (su fun w => bi (LB D sb q w) * xl (gb sb) (ga sa) (off D sb sa) w) (su fun t => bi (LA D sa p t) * yl (gb sb) (ga sa) (off D sb sa) t) := by
  have pp := pl_12 (gb_lt sb q)
  unfold VR edgeVal valn HR
  dsimp only
  rw [ip, pp.2.1]
  unfold dev
  simp only [add_sub_self]
  rfl
theorem Close.value_L (h : Close L a b D sb sa) (hL : 1000 ≤ L) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (hδ : 0 ≤ δ ∧ δ ≤ 1) (hm2 : (3 * a : Int) ≤ m + 1 + δ) (hn2 : 3 * b ≤ n + 2) (ha : 1000 ≤ a) (hb : 1000 ≤ b)
    (q : Fin n) (p : Fin m) (r : OL (gb sb) (ga sa) (off D sb sa) q p = true) :
    3 * (a * lf (LB D sb) q) + 3 * (b * lf (LA D sa) p) - 5 * (a + b * δ) - lossFull a b sb sa ≤ VL a b D sb sa q p := by
  have jq := gb_lt sb q
  have x := h.up_a hL
  have y := h.up_b hL
  have s1 := (ord_b (D := D) h.rb).size q
  have s2 := (ord_a (D := D) h.ra).size p
  have ip : ga sa p = pl (gb sb q) 1 := ol_iff r
  rw [VL_eq ip]
  exact coarse_value (d := 3 * a - m) (d' := 3 * b - n) (by omega) (by omega) (lf_nonneg q) (lf_nonneg p) (by unfold dev; omega) (by rw [← ip]; unfold dev; omega) (hundredth hL (by omega) (lf_nonneg q) (h.xr_before hL (by omega) q)) (hundredth hL (by omega) (lf_nonneg p) (h.yr_before hL (by omega) p))
    (by rw [rot3 (dev (ga sa) a) jq, dev_sum h.ga_lt a]; omega) (by rw [rot3 (dev (gb sb) b) jq, dev_sum (gb_lt sb) b]; omega)
    (rot3 (fun i => pos (dev (ga sa) a i)) jq).symm (rot3 (fun i => pos (dev (gb sb) b i)) jq).symm x.2 y.2 hδ (by omega) (by omega)
theorem Close.value_R (h : Close L a b D sb sa) (hL : 1000 ≤ L) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (hδ : 0 ≤ δ ∧ δ ≤ 1) (hm2 : (3 * a : Int) ≤ m + 1 + δ) (hn2 : 3 * b ≤ n + 2) (ha : 1000 ≤ a) (hb : 1000 ≤ b)
    (q : Fin n) (p : Fin m) (r : OR (gb sb) (ga sa) (off D sb sa) q p = true) :
    3 * (a * rg (LB D sb) q) + 3 * (b * rg (LA D sa) p) - 5 * (a + b * δ) - lossFull a b sb sa ≤ VR a b D sb sa q p := by
  have jq := gb_lt sb q
  have x := h.up_a hL
  have y := h.up_b hL
  have s1 := (ord_b (D := D) h.rb).size q
  have s2 := (ord_a (D := D) h.ra).size p
  have ip : ga sa p = pl (gb sb q) 1 := or_iff r
  rw [VR_eq ip]
  exact coarse_value (d := 3 * a - m) (d' := 3 * b - n) (by omega) (by omega) (rg_nonneg q) (rg_nonneg p) (by unfold dev; omega) (by rw [← ip]; unfold dev; omega) (hundredth hL (by omega) (rg_nonneg q) (h.xl_before hL (by omega) q)) (hundredth hL (by omega) (rg_nonneg p) (h.yl_before hL (by omega) p))
    (by have := rot3 (dev (ga sa) a) jq; have := dev_sum h.ga_lt a; omega) (by have := rot3 (dev (gb sb) b) jq; have := dev_sum (gb_lt sb) b; omega)
    (by have : _ = excess (ga sa) a := rot3 (fun i => pos (dev (ga sa) a i)) jq; omega) (by have : _ = excess (gb sb) b := rot3 (fun i => pos (dev (gb sb) b i)) jq; omega) x.2 y.2 hδ (by omega) (by omega)
end
end BookCrossing.Stable
