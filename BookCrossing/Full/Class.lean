import BookCrossing.Full.Pair
/-!
# The value of a wrong edge between opposite groups

Such an edge has at least the weight of one of its ends, up to a loss because of groups of a wrong size.
The only exception is the edge between two vertices at the ends of their groups, and only for one pair of groups; this edge has a value of at least 0.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- the value of an edge as a number -/
def valn (a b l r l' r' h0 h1 h2 e0 e1 e2 X Y : Int) : Int :=
  4 * ((b + h1) * (a + e2) - l * l' - r * r' + ((a + e0) * l - 2 * X) + ((b + h2) * l' - 2 * Y)) - 4 * (r * l') - 4 * (r' * l) - 4 * (r * pos (-e1)) - 4 * (r' * pos (-h0))
theorem pos_neg (x : Int) : pos (-x) = pos x - x := by unfold pos; split <;> split <;> omega
theorem valn_eq {a b l r l' r' h0 h1 h2 e0 e1 e2 X Y : Int} (s : l + r + 1 = b + h0) (s' : l' + r' + 1 = a + e1) :
    valn a b l r l' r' h0 h1 h2 e0 e1 e2 X Y = 4 * (b * (e2 + 1 - pos e1) + a * (h1 + 1 - pos h0) + h1 * e2 - (h0 - 1) * (pos e1 - 1) - (e1 - 1) * (pos h0 - h0)
      + l * (a + e0 + (pos e1 - e1)) + l' * (b + h2 + (pos h0 - h0)) - 2 * X - 2 * Y) := by
  unfold valn
  rw [pos_neg, pos_neg]
  have er : r = b + h0 - 1 - l := by omega
  have er' : r' = a + e1 - 1 - l' := by omega
  rw [er, er']; grind

/-- groups of the right sizes -/
theorem class_right {a b l l' h0 h1 h2 e0 e1 e2 X Y d d' : Int} (ha : 1000 ≤ a) (hb : 1000 ≤ b) (hl : 0 ≤ l) (hl' : 0 ≤ l') (hX : 100 * X ≤ a * l) (hY : 100 * Y ≤ b * l')
    (e : e0 + e1 + e2 = -d) (h : h0 + h1 + h2 = -d') (p0 : e0 ≤ 0) (p1 : e1 ≤ 0) (p2 : e2 ≤ 0) (q0 : h0 ≤ 0) (q1 : h1 ≤ 0) (q2 : h2 ≤ 0)
    (hd : (d = 0 ∨ d = 1) ∧ (d' = 0 ∨ d' = 1) ∨ d = 0 ∧ d' = 2 ∧ a + 1 ≤ b) :
    let V := 4 * (b * (e2 + 1) + a * (h1 + 1) + h1 * e2 + (h0 - 1) + (e1 - 1) * h0 + l * (a + e0 - e1) + l' * (b + h2 - h0) - 2 * X - 2 * Y)
    (l = 0 ∧ l' = 0 ∧ 0 ≤ V ∧ h1 = -d' ∧ 1 ≤ d') ∨ a * (l + 1) ≤ V ∨ b * (l' + 1) ≤ V := by
  intro V
  have k1 : 1000 * l ≤ a * l := Int.mul_le_mul_of_nonneg_right ha hl
  have k2 : 1000 * l' ≤ b * l' := Int.mul_le_mul_of_nonneg_right hb hl'
  have k3 : l = 0 ∨ a ≤ a * l := by
    rcases (by omega : l = 0 ∨ 1 ≤ l) with g | g
    · exact Or.inl g
    · right; have := Int.mul_le_mul_of_nonneg_left g (by omega : 0 ≤ a); omega
  have k4 : l' = 0 ∨ b ≤ b * l' := by
    rcases (by omega : l' = 0 ∨ 1 ≤ l') with g | g
    · exact Or.inl g
    · right; have := Int.mul_le_mul_of_nonneg_left g (by omega : 0 ≤ b); omega
  have c1 : (e0 = 0 ∨ e0 = -1) ∧ (e1 = 0 ∨ e1 = -1) ∧ (e2 = 0 ∨ e2 = -1) := by omega
  have c2 : (h0 = 0 ∨ h0 = -1 ∨ h0 = -2) ∧ (h1 = 0 ∨ h1 = -1 ∨ h1 = -2) ∧ (h2 = 0 ∨ h2 = -1 ∨ h2 = -2) := by omega
  have a1 : a * (l + 1) = a * l + a := by grind
  have a2 : b * (l' + 1) = b * l' + b := by grind
  have a3 : l * a = a * l := Int.mul_comm _ _
  have a4 : l' * b = b * l' := Int.mul_comm _ _
  rw [a1, a2]
  obtain ⟨g0, g1, g2⟩ := c1
  obtain ⟨f0, f1, f2⟩ := c2
  rcases g0 with rfl | rfl <;> rcases g1 with rfl | rfl <;> rcases g2 with rfl | rfl <;> first
    | (exfalso; omega)
    | (rcases f0 with rfl | rfl | rfl <;> rcases f1 with rfl | rfl | rfl <;> rcases f2 with rfl | rfl | rfl <;> first
      | (exfalso; omega)
      | (show (l = 0 ∧ l' = 0 ∧ 0 ≤ 4 * _ ∧ _) ∨ _ ≤ 4 * _ ∨ _ ≤ 4 * _
         simp only [Int.mul_add, Int.mul_sub, Int.mul_neg, Int.mul_zero, Int.mul_one, a3, a4]
         omega))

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

theorem class_sum {A B C G H P Q R ay bx xy al bl lx ly l l' x y a b d' X Y : Int} (c : -(2 * P + 2 * xy + (y + d') + 1) ≤ C) (t1 : Q - 2 * bx ≤ A) (t2 : R - 2 * ay ≤ B)
    (t3 : al - lx - l ≤ G) (t4 : bl - ly - 2 * l' ≤ H) (t5 : 100 * lx ≤ al) (t6 : 100 * ly ≤ bl) (t7 : 1000 * l ≤ al) (t8 : 1000 * l' ≤ bl) (hX : 100 * X ≤ al) (hY : 100 * Y ≤ bl)
    (u1 : 100 * xy ≤ bx) (u2 : 1000 * x ≤ bx) (u3 : 1000 * y ≤ ay) (u4 : P ≤ xy + 2 * x + y + 2) (w1 : -(ay + bx) ≤ R) (w2 : 0 ≤ Q) (q1 : 0 ≤ ay) (q2 : 0 ≤ bx) (al0 : 0 ≤ al) (bl0 : 0 ≤ bl)
    (hd : d' ≤ 2) (g : b ≤ bx ∨ a ≤ ay) (ha : 1000 ≤ a) (hb : 1000 ≤ b) :
    al + a - 20 * (ay + bx) ≤ 4 * A + 4 * B + 4 * C + 4 * G + 4 * H - 8 * X - 8 * Y ∨ bl + b - 20 * (ay + bx) ≤ 4 * A + 4 * B + 4 * C + 4 * G + 4 * H - 8 * X - 8 * Y := by
  have s1 : -(ay + bx) ≤ 10 * C := by
    have : 1000 ≤ ay + bx := by omega
    clear t1 t2 t3 t4 t5 t6 t7 t8 hX hY w1 w2 al0 bl0 g ha hb
    omega
  have s2 : 9 * al ≤ 10 * G := by clear c t1 t2 t4 t6 t8 hY u1 u2 u3 u4 w1 w2 g; omega
  have s3 : 9 * bl ≤ 10 * H := by clear c t1 t2 t3 t5 t7 hX u1 u2 u3 u4 w1 w2 g; omega
  have s4 : -(3 * (ay + bx)) ≤ A + B := by clear c t3 t4 t5 t6 t7 t8 hX hY u1 u2 u3 u4 g; omega
  clear c t1 t2 t3 t4 t5 t6 t7 t8 u1 u2 u3 u4 w1 w2
  rcases g with g | g
  · right; omega
  · left; omega

/-- groups of a wrong size -/
theorem class_wrong {a b l l' h0 h1 h2 e0 e1 e2 x1 y0 x y X Y d d' : Int} (ha : 1000 ≤ a) (hb : 1000 ≤ b) (hl : 0 ≤ l) (hl' : 0 ≤ l') (hX : 100 * X ≤ a * l) (hY : 100 * Y ≤ b * l')
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : 100 * x ≤ a) (hy : 100 * y ≤ b) (hxy : 1 ≤ x ∨ 1 ≤ y)
    (E0 : -(x + d) ≤ e0) (E1 : -(x + d) ≤ e1 ∧ e1 ≤ x) (E2 : -(x + d) ≤ e2 ∧ e2 ≤ x) (H0 : -(y + d') ≤ h0 ∧ h0 ≤ y) (H1 : -(y + d') ≤ h1 ∧ h1 ≤ y) (H2 : -(y + d') ≤ h2)
    (X1 : 0 ≤ x1 ∧ x1 ≤ x ∧ e1 ≤ x1) (Y0 : 0 ≤ y0 ∧ y0 ≤ y ∧ h0 ≤ y0)
    (hd : (d = 0 ∨ d = 1) ∧ (d' = 0 ∨ d' = 1) ∨ d = 0 ∧ d' = 2 ∧ a + 1 ≤ b) :
    let V := 4 * (b * (e2 + 1 - x1) + a * (h1 + 1 - y0) + h1 * e2 - (h0 - 1) * (x1 - 1) - (e1 - 1) * (y0 - h0) + l * (a + e0 + (x1 - e1)) + l' * (b + h2 + (y0 - h0)) - 2 * X - 2 * Y)
    a * (l + 1) - 20 * (a * y + b * x) ≤ V ∨ b * (l' + 1) - 20 * (a * y + b * x) ≤ V := by
  intro V
  have hd1 : 0 ≤ d ∧ d ≤ 1 := by omega
  have hd2 : 0 ≤ d' ∧ d' ≤ 2 := by omega
  have c := class_const E1 E2 H0 H1 ⟨X1.1, X1.2.1⟩ ⟨Y0.1, Y0.2.1⟩ Y0.2.2 (by omega) (by omega)
  -- the terms with `a` and `b`
  have t1 : b * (1 - d) - 2 * (b * x) ≤ b * (e2 + 1 - x1) := by
    have p1 := Int.mul_nonneg (by omega : 0 ≤ b) (by omega : 0 ≤ (e2 + 1 - x1) - (1 - d - 2 * x)); grind
  have t2 : a * (1 - d') - 2 * (a * y) ≤ a * (h1 + 1 - y0) := by
    have p1 := Int.mul_nonneg (by omega : 0 ≤ a) (by omega : 0 ≤ (h1 + 1 - y0) - (1 - d' - 2 * y)); grind
  have t3 : l * a - l * x - l ≤ l * (a + e0 + (x1 - e1)) := by
    have p1 := Int.mul_nonneg hl (by omega : 0 ≤ (a + e0 + (x1 - e1)) - (a - x - 1)); grind
  have t4 : l' * b - l' * y - 2 * l' ≤ l' * (b + h2 + (y0 - h0)) := by
    have p1 := Int.mul_nonneg hl' (by omega : 0 ≤ (b + h2 + (y0 - h0)) - (b - y - 2)); grind
  have t5 : 100 * (l * x) ≤ a * l := by
    have p1 := Int.mul_le_mul_of_nonneg_left hx hl; grind
  have t6 : 100 * (l' * y) ≤ b * l' := by
    have p1 := Int.mul_le_mul_of_nonneg_left hy hl'; grind
  have t7 : 1000 * l ≤ a * l := Int.mul_le_mul_of_nonneg_right ha hl
  have t8 : 1000 * l' ≤ b * l' := Int.mul_le_mul_of_nonneg_right hb hl'
  -- the small terms
  have u1 : 100 * (x * y) ≤ b * x := by
    have p1 := Int.mul_le_mul_of_nonneg_left hy hx0; grind
  have u2 : 1000 * x ≤ b * x := Int.mul_le_mul_of_nonneg_right hb hx0
  have u3 : 1000 * y ≤ a * y := Int.mul_le_mul_of_nonneg_right ha hy0
  have u4 : (x + d) * (y + d') ≤ x * y + 2 * x + y + 2 := by
    have p1 := Int.mul_nonneg hx0 (by omega : 0 ≤ 2 - d')
    have p2 := Int.mul_nonneg hy0 (by omega : 0 ≤ 1 - d)
    have p3 : d * d' ≤ 2 := by
      rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> omega
    grind
  -- the loss because of `d' = 2`
  have w1 : -(a * y + b * x) ≤ a * (1 - d') := by
    have q1 := Int.mul_nonneg (by omega : 0 ≤ a) hy0
    have q2 := Int.mul_nonneg (by omega : 0 ≤ b) hx0
    rcases (by omega : 0 ≤ 1 - d' ∨ d' = 2) with g | g
    · have := Int.mul_nonneg (by omega : 0 ≤ a) g; omega
    · subst g
      rcases hxy with g | g
      · have := Int.mul_le_mul_of_nonneg_left g (by omega : 0 ≤ b); omega
      · have := Int.mul_le_mul_of_nonneg_left g (by omega : 0 ≤ a); omega
  have w2 : 0 ≤ b * (1 - d) := Int.mul_nonneg (by omega) (by omega)
  have al : 0 ≤ a * l := Int.mul_nonneg (by omega) hl
  have bl : 0 ≤ b * l' := Int.mul_nonneg (by omega) hl'
  have a3 : l * a = a * l := Int.mul_comm _ _
  have a4 : l' * b = b * l' := Int.mul_comm _ _
  have a1 : a * (l + 1) = a * l + a := by grind
  have a2 : b * (l' + 1) = b * l' + b := by grind
  have hV : ∀ A B C E F G H : Int, 4 * (A + B + C - E - F + G + H - 2 * X - 2 * Y) = 4 * A + 4 * B + 4 * (C - E - F) + 4 * G + 4 * H - 8 * X - 8 * Y := by intros; omega
  have q1 := Int.mul_nonneg (by omega : 0 ≤ a) hy0
  have q2 := Int.mul_nonneg (by omega : 0 ≤ b) hx0
  have g1 : 1 ≤ x → b ≤ b * x := fun g => by have := Int.mul_le_mul_of_nonneg_left g (by omega : 0 ≤ b); omega
  have g2 : 1 ≤ y → a ≤ a * y := fun g => by have := Int.mul_le_mul_of_nonneg_left g (by omega : 0 ≤ a); omega
  show a * (l + 1) - _ ≤ 4 * _ ∨ b * (l' + 1) - _ ≤ 4 * _
  rw [a1, a2, hV]
  rw [a3] at t3
  rw [a4] at t4
  exact class_sum c t1 t2 t3 t4 t5 t6 t7 t8 hX hY u1 u2 u3 u4 w1 w2 q1 q2 al bl hd2.2 (hxy.imp g1 g2) ha hb

/-- **The three classes of wrong edges**: a corner with a value of at least 0, or an edge with the weight `a (l + 1)` or `b (l' + 1)` up to the loss because of groups of a wrong size. -/
theorem edge_class {a b l r l' r' h0 h1 h2 e0 e1 e2 X Y d d' x y : Int} (ha : 1000 ≤ a) (hb : 1000 ≤ b) (hl : 0 ≤ l) (hl' : 0 ≤ l')
    (s : l + r + 1 = b + h0) (s' : l' + r' + 1 = a + e1) (hX : 100 * X ≤ a * l) (hY : 100 * Y ≤ b * l')
    (e : e0 + e1 + e2 = -d) (h : h0 + h1 + h2 = -d') (hx : x = pos e0 + pos e1 + pos e2) (hy : y = pos h0 + pos h1 + pos h2) (hxa : 100 * x ≤ a) (hyb : 100 * y ≤ b)
    (hd : (d = 0 ∨ d = 1) ∧ (d' = 0 ∨ d' = 1) ∨ d = 0 ∧ d' = 2 ∧ a + 1 ≤ b) :
    (l = 0 ∧ l' = 0 ∧ 0 ≤ valn a b l r l' r' h0 h1 h2 e0 e1 e2 X Y ∧ h1 = -d' ∧ 1 ≤ d' ∧ y = 0) ∨
      a * (l + 1) - 20 * (a * y + b * x) ≤ valn a b l r l' r' h0 h1 h2 e0 e1 e2 X Y ∨ b * (l' + 1) - 20 * (a * y + b * x) ≤ valn a b l r l' r' h0 h1 h2 e0 e1 e2 X Y := by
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
  rcases (by omega : (x = 0 ∧ y = 0) ∨ (1 ≤ x ∨ 1 ≤ y)) with g | g
  · have k := class_right ha hb hl hl' hX hY e h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd
    rw [(by omega : pos e1 = 0), (by omega : pos h0 = 0), g.1, g.2]
    have id : 4 * (b * (e2 + 1 - 0) + a * (h1 + 1 - 0) + h1 * e2 - (h0 - 1) * (0 - 1) - (e1 - 1) * (0 - h0) + l * (a + e0 + (0 - e1)) + l' * (b + h2 + (0 - h0)) - 2 * X - 2 * Y) =
        4 * (b * (e2 + 1) + a * (h1 + 1) + h1 * e2 + (h0 - 1) + (e1 - 1) * h0 + l * (a + e0 - e1) + l' * (b + h2 - h0) - 2 * X - 2 * Y) := by grind
    rw [id]
    rcases k with k | k | k
    · exact Or.inl ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2, rfl⟩
    · right; left; omega
    · right; right; omega
  · right
    have hd1 : 0 ≤ d ∧ 0 ≤ d' := by omega
    exact class_wrong ha hb hl hl' hX hY (by omega) (by omega) hxa hyb g (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ hd
end BookCrossing.Stable
