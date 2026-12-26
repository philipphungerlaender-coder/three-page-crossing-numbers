import BookCrossing.Stable.Order
/-!
# Wrong edges between opposite groups: inequalities for one pair and for one edge
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- positive part -/
def pos (x : Int) : Int := if 0 ≤ x then x else 0
theorem pos_nonneg (x : Int) : 0 ≤ pos x := by unfold pos; split <;> omega
theorem le_pos (x : Int) : x ≤ pos x := by unfold pos; split <;> omega
theorem pos_le {x y : Int} (h : x ≤ y) (h0 : 0 ≤ y) : pos x ≤ y := by unfold pos; split <;> omega
theorem pos_of_nonneg {x : Int} (h : 0 ≤ x) : pos x = x := ite_eq_left h
theorem pos_of_neg {x : Int} (h : x ≤ 0) : pos x = 0 := by unfold pos; split <;> omega

/-- the loss by wrong edges to a neighbouring group is paid by the squares -/
theorem pair_ineq (e x y E F : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hE : 0 ≤ E) (hF : 0 ≤ F) :
    3 * (pos e * pos e) - 3 * (E * E) - 3 * (F * F) - 4 * (E * pos (-e)) - 4 * (F * pos (-e)) ≤ 3 * ((e + x + y) * (e + x + y)) - 4 * (E * y) - 4 * (F * x) := by
  have a1 := Int.mul_nonneg hE hx
  have a2 := Int.mul_nonneg hF hy
  have a3 := mul_self_nonneg (E - F)
  have a4 := mul_self_nonneg E
  have a5 := mul_self_nonneg F
  have a6 := mul_self_nonneg (3 * (e + x + y) - 2 * (E + F))
  have a7 := mul_self_nonneg (3 * (x + y) - 2 * (E + F))
  rcases Int.le_total 0 e with h | h
  · rw [pos_of_nonneg h, pos_of_neg (by omega : -e ≤ 0)]
    have b1 := Int.mul_nonneg h hx
    have b2 := Int.mul_nonneg h hy
    grind
  · rw [pos_of_neg h, pos_of_nonneg (by omega : 0 ≤ -e)]
    grind

section
variable {n : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool}
theorem pair_sum (e x y E F : Fin n → Int) (he : ∀ v w, R v w = true → e v = e w) (hx : ∀ v, 0 ≤ x v) (hy : ∀ v, 0 ≤ y v) (hE : ∀ v, 0 ≤ E v) (hF : ∀ v, 0 ≤ F v) :
    (su fun v => su fun w => bi (R v w) * (3 * (pos (e v) * pos (e v)))) - (su fun v => rg R v * (3 * (E v * E v) + 4 * (E v * pos (-e v)))) - (su fun w => lf R w * (3 * (F w * F w) + 4 * (F w * pos (-e w)))) ≤
      (su fun v => su fun w => bi (R v w) * (3 * ((e v + x v + y w) * (e v + x v + y w)))) - 4 * (su fun v => E v * su fun w => bi (R v w) * y w) - 4 * su fun w => F w * su fun v => bi (R v w) * x v := by
  have e1 : (su fun v => rg R v * (3 * (E v * E v) + 4 * (E v * pos (-e v)))) = su fun v => su fun w => bi (R v w) * (3 * (E v * E v) + 4 * (E v * pos (-e v))) := su_congr fun v => (su_smul' _ _).symm
  have e2 : (su fun w => lf R w * (3 * (F w * F w) + 4 * (F w * pos (-e w)))) = su fun v => su fun w => bi (R v w) * (3 * (F w * F w) + 4 * (F w * pos (-e w))) := by
    rw [su_comm fun v w => bi (R v w) * (3 * (F w * F w) + 4 * (F w * pos (-e w)))]
    exact su_congr fun v => (su_smul' _ _).symm
  have e3 : (su fun v => E v * su fun w => bi (R v w) * y w) = su fun v => su fun w => bi (R v w) * (E v * y w) :=
    su_congr fun v => by rw [← su_smul]; exact su_congr fun w => Int.mul_left_comm _ _ _
  have e4 : (su fun w => F w * su fun v => bi (R v w) * x v) = su fun v => su fun w => bi (R v w) * (F w * x v) := by
    rw [su_comm fun v w => bi (R v w) * (F w * x v)]
    exact su_congr fun v => by rw [← su_smul]; exact su_congr fun w => Int.mul_left_comm _ _ _
  rw [e1, e2, e3, e4, ← su_smul, ← su_smul, ← su_sub, ← su_sub, ← su_sub, ← su_sub]
  refine su_le fun v => ?_
  rw [← su_smul, ← su_smul, ← su_sub, ← su_sub, ← su_sub, ← su_sub]
  refine su_le fun w => ?_
  have h : bi (R v w) * (3 * (pos (e v) * pos (e v)) - 3 * (E v * E v) - 3 * (F w * F w) - 4 * (E v * pos (-e v)) - 4 * (F w * pos (-e w))) ≤
      bi (R v w) * (3 * ((e v + x v + y w) * (e v + x v + y w)) - 4 * (E v * y w) - 4 * (F w * x v)) := bi_mul_le fun r => by
    have := pair_ineq (e v) (x v) (y w) (E v) (F w) (hx v) (hy w) (hE v) (hF w)
    rwa [← he v w r]
  grind
end

/-- the terms that belong to one wrong edge between opposite groups -/
theorem edge_ineq {a b l r l' r' h1 h2 h3 e1 e2 e3 X Y u v x y : Int} (ha : 1 ≤ a) (hb : 1 ≤ b) (hl : 0 ≤ l) (hr : 0 ≤ r) (hl' : 0 ≤ l') (hr' : 0 ≤ r')
    (s : l + r + 1 = b + h1) (s' : l' + r' + 1 = a + e1) (hX : 8 * X ≤ a * l) (hY : 8 * Y ≤ b * l')
    (hx : x ≤ a) (hy : y ≤ b) (e1x : -x ≤ e1 ∧ e1 ≤ x) (e2x : -x ≤ e2 ∧ e2 ≤ x) (e3x : -x ≤ e3 ∧ e3 ≤ x) (h1y : -y ≤ h1 ∧ h1 ≤ y) (h2y : -y ≤ h2 ∧ h2 ≤ y) (h3y : -y ≤ h3 ∧ h3 ≤ y)
    (hu : u ≤ x) (hv : v ≤ y) :
    a * (l + 1) + b * (l' + 1) - 33 * (a * y + b * x) ≤
      4 * ((b + h2) * (a + e2) - l * l' - r * r' + ((a + e3) * l - 2 * X) + ((b + h3) * l' - 2 * Y)) - 3 * r * (2 * l' + 1) - 3 * r' * (2 * l + 1) - 4 * r * u - 4 * r' * v := by
  have x0 : 0 ≤ x := by omega
  have y0 : 0 ≤ y := by omega
  have er : r = b + h1 - 1 - l := by omega
  have er' : r' = a + e1 - 1 - l' := by omega
  have l2 : l ≤ 2 * b := by omega
  have r2 : r ≤ 2 * b := by omega
  have l2' : l' ≤ 2 * a := by omega
  have r2' : r' ≤ 2 * a := by omega
  have p1 : 0 ≤ b * (e2 + x) := Int.mul_nonneg (by omega) (by omega)
  have p2 : 0 ≤ b * (x - e1) := Int.mul_nonneg (by omega) (by omega)
  have p3 : 0 ≤ a * (h2 + y) := Int.mul_nonneg (by omega) (by omega)
  have p4 : 0 ≤ a * (y - h1) := Int.mul_nonneg (by omega) (by omega)
  have p5 : 0 ≤ (y + h2) * (x + e2) := Int.mul_nonneg (by omega) (by omega)
  have p6 : 0 ≤ (y - h2) * (x - e2) := Int.mul_nonneg (by omega) (by omega)
  have p7 : 0 ≤ (y - h1) * (x + e1) := Int.mul_nonneg (by omega) (by omega)
  have p8 : 0 ≤ (y + h1) * (x - e1) := Int.mul_nonneg (by omega) (by omega)
  have p9 : 0 ≤ y * (a - x) := Int.mul_nonneg y0 (by omega)
  have p10 : 0 ≤ x * (b - y) := Int.mul_nonneg x0 (by omega)
  have p11 : 0 ≤ y * (a - 1) := Int.mul_nonneg y0 (by omega)
  have p12 : 0 ≤ x * (b - 1) := Int.mul_nonneg x0 (by omega)
  have p13 : 0 ≤ l * l' := Int.mul_nonneg hl hl'
  have p14 : 0 ≤ l * (e3 + x) := Int.mul_nonneg hl (by omega)
  have p15 : 0 ≤ l * (x - e1) := Int.mul_nonneg hl (by omega)
  have p16 : 0 ≤ x * (2 * b - l) := Int.mul_nonneg x0 (by omega)
  have p17 : 0 ≤ l' * (h3 + y) := Int.mul_nonneg hl' (by omega)
  have p18 : 0 ≤ l' * (y - h1) := Int.mul_nonneg hl' (by omega)
  have p19 : 0 ≤ y * (2 * a - l') := Int.mul_nonneg y0 (by omega)
  have p20 : 0 ≤ r * (x - u) := Int.mul_nonneg hr (by omega)
  have p21 : 0 ≤ x * (2 * b - r) := Int.mul_nonneg x0 (by omega)
  have p22 : 0 ≤ r' * (y - v) := Int.mul_nonneg hr' (by omega)
  have p23 : 0 ≤ y * (2 * a - r') := Int.mul_nonneg y0 (by omega)
  have id : 4 * ((b + h2) * (a + e2) - l * l' - r * r' + ((a + e3) * l - 2 * X) + ((b + h3) * l' - 2 * Y)) - 3 * r * (2 * l' + 1) - 3 * r' * (2 * l + 1) - 4 * r * u - 4 * r' * v
      - (a * (l + 1) + b * (l' + 1) - 33 * (a * y + b * x)) =
      2 + (y + h1) + (x + e1) + 5 * l + 5 * l' + (a * l - 8 * X) + (b * l' - 8 * Y) + 4 * (b * (e2 + x)) + 4 * (b * (x - e1)) + 4 * (a * (h2 + y)) + 4 * (a * (y - h1))
      + 2 * ((y + h2) * (x + e2)) + 2 * ((y - h2) * (x - e2)) + 2 * ((y - h1) * (x + e1)) + 2 * ((y + h1) * (x - e1)) + 4 * (y * (a - x)) + 4 * (x * (b - y)) + y * (a - 1) + x * (b - 1)
      + 4 * (l * l') + 4 * (l * (e3 + x)) + 2 * (l * (x - e1)) + 6 * (x * (2 * b - l)) + 4 * (l' * (h3 + y)) + 2 * (l' * (y - h1)) + 6 * (y * (2 * a - l'))
      + 4 * (r * (x - u)) + 4 * (x * (2 * b - r)) + 4 * (r' * (y - v)) + 4 * (y * (2 * a - r')) := by
    rw [er, er']; grind
  omega
end BookCrossing.Stable
