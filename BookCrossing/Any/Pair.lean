import BookCrossing.Stable.Lower
/-!
# The inequalities for one pair, for one edge and for words, if `m` and `n` need not be divisible by 3

Here `a` and `b` are a third of `m` and `n`, rounded up, and `d = 3 a - m`, `d' = 3 b - n` are 0, 1 or 2.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem pair_ineq_any (e x y E F : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hE : 0 ≤ E) (hF : 0 ≤ F) :
    3 * (pos e * pos e) - 3 * (E * E) - 3 * (F * F) - 4 * (E * pos (-e)) - 4 * (F * pos (-e)) ≤ 3 * (pos (e + x + y) * pos (e + x + y)) - 4 * (E * y) - 4 * (F * x) := by
  by_cases h : 0 ≤ e + x + y
  · rw [pos_of_nonneg h]; exact pair_ineq e x y E F hx hy hE hF
  · rw [pos_of_neg (by omega : e + x + y ≤ 0), pos_of_neg (by omega : e ≤ 0), pos_of_nonneg (by omega : 0 ≤ -e)]
    have a1 := Int.mul_nonneg hE (by omega : 0 ≤ -e - y)
    have a2 := Int.mul_nonneg hF (by omega : 0 ≤ -e - x)
    have a4 := mul_self_nonneg E
    have a5 := mul_self_nonneg F
    grind

section
variable {n : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool}
theorem pair_sum_any (e x y E F : Fin n → Int) (he : ∀ v w, R v w = true → e v = e w) (hx : ∀ v, 0 ≤ x v) (hy : ∀ v, 0 ≤ y v) (hE : ∀ v, 0 ≤ E v) (hF : ∀ v, 0 ≤ F v) :
    (su fun v => su fun w => bi (R v w) * (3 * (pos (e v) * pos (e v)))) - (su fun v => rg R v * (3 * (E v * E v) + 4 * (E v * pos (-e v)))) - (su fun w => lf R w * (3 * (F w * F w) + 4 * (F w * pos (-e w)))) ≤
      (su fun v => su fun w => bi (R v w) * (3 * (pos (e v + x v + y w) * pos (e v + x v + y w)))) - 4 * (su fun v => E v * su fun w => bi (R v w) * y w) - 4 * su fun w => F w * su fun v => bi (R v w) * x v := by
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
      bi (R v w) * (3 * (pos (e v + x v + y w) * pos (e v + x v + y w)) - 4 * (E v * y w) - 4 * (F w * x v)) := bi_mul_le fun r => by
    have := pair_ineq_any (e v) (x v) (y w) (E v) (F w) (hx v) (hy w) (hE v) (hF w)
    rwa [← he v w r]
  grind
end

/-- the terms that belong to one wrong edge between opposite groups -/
theorem edge_ineq_any {a b l r l' r' h1 h2 h3 e1 e2 e3 X Y u v x y d d' : Int} (ha : 1000 ≤ a) (hb : 1000 ≤ b) (hl : 0 ≤ l) (hr : 0 ≤ r) (hl' : 0 ≤ l') (hr' : 0 ≤ r')
    (s : l + r + 1 = b + h1) (s' : l' + r' + 1 = a + e1) (hX : 100 * X ≤ a * l) (hY : 100 * Y ≤ b * l')
    (x0 : 0 ≤ x) (y0 : 0 ≤ y) (hx : 100 * x ≤ a) (hy : 100 * y ≤ b) (hd : 0 ≤ d ∧ d ≤ 2) (hd' : 0 ≤ d' ∧ d' ≤ 2)
    (e1x : -(x + d) ≤ e1 ∧ e1 ≤ x) (e2x : -(x + d) ≤ e2 ∧ e2 ≤ x) (e3x : -(x + d) ≤ e3 ∧ e3 ≤ x) (h1y : -(y + d') ≤ h1 ∧ h1 ≤ y) (h2y : -(y + d') ≤ h2 ∧ h2 ≤ y) (h3y : -(y + d') ≤ h3 ∧ h3 ≤ y)
    (hu : u ≤ x + d) (hv : v ≤ y + d') :
    a * (l + 1) + b * (l' + 1) - (33 * (a * y + b * x) + 9 * (a * d' + b * d)) ≤
      4 * ((b + h2) * (a + e2) - l * l' - r * r' + ((a + e3) * l - 2 * X) + ((b + h3) * l' - 2 * Y)) - 3 * r * (2 * l' + 1) - 3 * r' * (2 * l + 1) - 4 * r * u - 4 * r' * v := by
  have er : r = b + h1 - 1 - l := by omega
  have er' : r' = a + e1 - 1 - l' := by omega
  have p1 : 0 ≤ b * (e2 + (x + d)) := Int.mul_nonneg (by omega) (by omega)
  have p2 : 0 ≤ b * (x - e1) := Int.mul_nonneg (by omega) (by omega)
  have p3 : 0 ≤ a * (h2 + (y + d')) := Int.mul_nonneg (by omega) (by omega)
  have p4 : 0 ≤ a * (y - h1) := Int.mul_nonneg (by omega) (by omega)
  have p5 : 0 ≤ ((y + d') + h2) * ((x + d) + e2) := Int.mul_nonneg (by omega) (by omega)
  have p6 : 0 ≤ ((y + d') - h2) * ((x + d) - e2) := Int.mul_nonneg (by omega) (by omega)
  have p7 : 0 ≤ ((y + d') - h1) * ((x + d) + e1) := Int.mul_nonneg (by omega) (by omega)
  have p8 : 0 ≤ ((y + d') + h1) * ((x + d) - e1) := Int.mul_nonneg (by omega) (by omega)
  have p13 : 0 ≤ l * l' := Int.mul_nonneg hl hl'
  have p14 : 0 ≤ l * (e3 + (x + d)) := Int.mul_nonneg hl (by omega)
  have p15 : 0 ≤ l * (x - e1) := Int.mul_nonneg hl (by omega)
  have p17 : 0 ≤ l' * (h3 + (y + d')) := Int.mul_nonneg hl' (by omega)
  have p18 : 0 ≤ l' * (y - h1) := Int.mul_nonneg hl' (by omega)
  have p20 : 0 ≤ r * ((x + d) - u) := Int.mul_nonneg hr (by omega)
  have p21 : 0 ≤ (x + d) * (b + y - r) := Int.mul_nonneg (by omega) (by omega)
  have p22 : 0 ≤ r' * ((y + d') - v) := Int.mul_nonneg hr' (by omega)
  have p23 : 0 ≤ (y + d') * (a + x - r') := Int.mul_nonneg (by omega) (by omega)
  -- small terms
  have q1 : 0 ≤ l * (a - 10 * x - 100 * d) := Int.mul_nonneg hl (by omega)
  have q2 : 0 ≤ l' * (b - 10 * y - 100 * d') := Int.mul_nonneg hl' (by omega)
  have q3 : 0 ≤ (a - 100 * x) * y := Int.mul_nonneg (by omega) y0
  have q4 : 0 ≤ (a - 100 * x) * d' := Int.mul_nonneg (by omega) hd'.1
  have q5 : 0 ≤ (b - 100 * y) * x := Int.mul_nonneg (by omega) x0
  have q6 : 0 ≤ (b - 100 * y) * d := Int.mul_nonneg (by omega) hd.1
  have q7 : 0 ≤ (a - 100 * d) * d' := Int.mul_nonneg (by omega) hd'.1
  have q8 : 0 ≤ (a - 1000) * y := Int.mul_nonneg (by omega) y0
  have q9 : 0 ≤ (b - 1000) * x := Int.mul_nonneg (by omega) x0
  have q10 : 0 ≤ (a - 1000) * d' := Int.mul_nonneg (by omega) hd'.1
  have q11 : 0 ≤ (b - 1000) * d := Int.mul_nonneg (by omega) hd.1
  have q12 : 0 ≤ x * y := Int.mul_nonneg x0 y0
  have q13 : 0 ≤ x * d' := Int.mul_nonneg x0 hd'.1
  have q14 : 0 ≤ y * d := Int.mul_nonneg y0 hd.1
  have q15 : 0 ≤ d * d' := Int.mul_nonneg hd.1 hd'.1
  have q16 : 0 ≤ l * x := Int.mul_nonneg hl x0
  have q17 : 0 ≤ l' * y := Int.mul_nonneg hl' y0
  have q18 : 0 ≤ l * d := Int.mul_nonneg hl hd.1
  have q19 : 0 ≤ l' * d' := Int.mul_nonneg hl' hd'.1
  have id : 4 * ((b + h2) * (a + e2) - l * l' - r * r' + ((a + e3) * l - 2 * X) + ((b + h3) * l' - 2 * Y)) - 3 * r * (2 * l' + 1) - 3 * r' * (2 * l + 1) - 4 * r * u - 4 * r' * v
      - (a * (l + 1) + b * (l' + 1) - (33 * (a * y + b * x) + 9 * (a * d' + b * d))) =
      2 + 4 * (b * (e2 + (x + d))) + 4 * (b * (x - e1)) + 4 * (a * (h2 + (y + d'))) + 4 * (a * (y - h1)) + 2 * (((y + d') + h2) * ((x + d) + e2)) + 2 * (((y + d') - h2) * ((x + d) - e2))
      + 2 * (((y + d') - h1) * ((x + d) + e1)) + 2 * (((y + d') + h1) * ((x + d) - e1)) + (h1 + (y + d')) + (e1 + (x + d)) + 4 * (l * l') + 5 * l + 5 * l'
      + 4 * (l * (e3 + (x + d))) + 2 * (l * (x - e1)) + 4 * (l' * (h3 + (y + d'))) + 2 * (l' * (y - h1)) + 4 * (r * ((x + d) - u)) + 4 * ((x + d) * (b + y - r)) + 4 * (r' * ((y + d') - v)) + 4 * ((y + d') * (a + x - r'))
      + (a * l - 8 * X - 6 * (l * x) - 4 * (l * d)) + (b * l' - 8 * Y - 6 * (l' * y) - 4 * (l' * d'))
      + (21 * (b * x) + 21 * (a * y) + b * d + a * d' - 16 * (x * y) - 12 * (x * d') - 12 * (y * d) - 8 * (d * d') - x - y - d - d') := by
    rw [er, er']; grind
  have r1 : 0 ≤ a * l - 8 * X - 6 * (l * x) - 4 * (l * d) := by grind
  have r2 : 0 ≤ b * l' - 8 * Y - 6 * (l' * y) - 4 * (l' * d') := by grind
  have r3 : 0 ≤ 21 * (b * x) + 21 * (a * y) + b * d + a * d' - 16 * (x * y) - 12 * (x * d') - 12 * (y * d) - 8 * (d * d') - x - y - d - d' := by grind
  omega
end BookCrossing.Stable
