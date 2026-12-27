import BookCrossing.Optimal.Star
/-! # The final estimate for one vertex -/
namespace BookCrossing.Stable.Star
open BookCrossing

theorem sq_nonneg' (x : Int) : 0 ≤ x * x := mul_self_nonneg x

/-- all terms that measure how far the edges at `q` are from the normal drawing -/
def pen (h r u k x y0 y2 z : Int) : Int :=
  2 * (h + r) * (u * k) + 2 * h * (k * u) + 4 * h * (k * k) + 2 * h * (x * x) + 2 * h * (y0 * y0) + 4 * r * (u * y0) + 4 * h * (u * y2) + 2 * r * ((y2 - k) * (y2 - k)) + 2 * r * ((z - k) * (z - k))

theorem cancel {x y c : Int} (hc : 0 < c) (h : c * x ≤ c * y) : x ≤ y := Int.le_of_mul_le_mul_left h hc
/-- `C w² ≤ c a²` and `t² c ≤ C` give `t w ≤ a` -/
theorem root {C c t w a : Int} (hc : 0 < c) (ha : 0 ≤ a) (ht : t * t * c ≤ C) (h : C * (w * w) ≤ c * (a * a)) : t * w ≤ a := by
  refine Classical.byContradiction fun hn => ?_
  have h0 : a + 1 ≤ t * w := by omega
  have h1 : 0 ≤ (t * w - a - 1) * (t * w + a + 1) := Int.mul_nonneg (by omega) (by omega)
  have h2 := Data.mul_le' (sq_nonneg' w) ht
  have h3 : 0 ≤ c * ((t * w - a - 1) * (t * w + a + 1)) := Int.mul_nonneg (by omega) h1
  have h4 := Int.mul_nonneg (Int.le_of_lt hc) ha
  grind

theorem consequences {a b K h r u k x y0 y2 z : Int} (hK : 1 ≤ K) (ha : 0 < a) (hb : 0 < b) (hh : 0 ≤ h) (hr : 0 ≤ r) (hu : a ≤ 20 * u) (hk : 0 ≤ k)
    (_hx : 0 ≤ x) (hy0 : 0 ≤ y0) (hy2 : 0 ≤ y2) (hy0' : y0 ≤ 2 * a) (hy2' : y2 ≤ 2 * a) (hβ : b ≤ 2 * (h + r))
    (H : 1000000 * (K * K) * pen h r u k x y0 y2 z ≤ 162 * (a * a * b)) :
    300 * (K * k) ≤ a ∧ K * (y0 + y2) ≤ a ∧ (b ≤ 8 * h → K * (x + k) ≤ a) ∧ (b ≤ 8 * r → K * z ≤ a) := by
  have u0 : 0 ≤ u := by omega
  have ab : 0 < a * b := Int.mul_pos ha hb
  have KK : 0 < K * K := Int.mul_pos (by omega) (by omega)
  have β0 : 0 ≤ h + r := Int.add_nonneg hh hr
  have t1 := Int.mul_nonneg β0 (Int.mul_nonneg u0 hk)
  have t2 := Int.mul_nonneg hh (Int.mul_nonneg hk u0)
  have t3 := Int.mul_nonneg hh (sq_nonneg' k)
  have t4 := Int.mul_nonneg hh (sq_nonneg' x)
  have t5 := Int.mul_nonneg hh (sq_nonneg' y0)
  have t6 := Int.mul_nonneg hr (Int.mul_nonneg u0 hy0)
  have t7 := Int.mul_nonneg hh (Int.mul_nonneg u0 hy2)
  have t8 := Int.mul_nonneg hr (sq_nonneg' (y2 - k))
  have t9 := Int.mul_nonneg hr (sq_nonneg' (z - k))
  -- every term is at most `pen`
  have key : ∀ t : Int, t ≤ pen h r u k x y0 y2 z → 1000000 * (K * K) * t ≤ 162 * (a * a * b) := fun t ht =>
    Int.le_trans (Int.mul_le_mul_of_nonneg_left ht (by omega)) H
  have hk1 : 300 * (K * k) ≤ a := by
    have g1 := key (2 * (h + r) * (u * k)) (by unfold pen; grind)
    have g2 := Int.mul_nonneg (Int.le_of_lt KK) (Int.mul_nonneg (Data.mul_le' hk hu) (Int.le_of_lt hb))
    have g3 := Int.mul_nonneg (Int.le_of_lt KK) (Data.mul_le' (Int.mul_nonneg u0 hk) hβ)
    have g4 : 1000000 * (K * K * k) ≤ 3240 * a := cancel ab (by grind)
    have g5 : 0 ≤ (K - 1) * (K * k) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) hk)
    grind
  have hx1 : b ≤ 8 * h → 36 * (K * x) ≤ a := fun hh8 => by
    have g1 := key (2 * h * (x * x)) (by unfold pen; grind)
    have g2 := Int.mul_nonneg (Int.le_of_lt KK) (Data.mul_le' (sq_nonneg' x) hh8)
    exact root (C := 1000000) (c := 648) (by omega) (by omega) (by omega) (cancel hb (by grind))
  have hz1 : b ≤ 8 * r → 36 * (K * (z - k)) ≤ a := fun hh8 => by
    have g1 := key (2 * r * ((z - k) * (z - k))) (by unfold pen; grind)
    have g2 := Int.mul_nonneg (Int.le_of_lt KK) (Data.mul_le' (sq_nonneg' (z - k)) hh8)
    exact root (C := 1000000) (c := 648) (by omega) (by omega) (by omega) (cancel hb (by grind))
  have hy1 : 12 * (K * y0) ≤ a := by
    have g1 := key (2 * h * (y0 * y0) + 4 * r * (u * y0)) (by unfold pen; grind)
    have g2 := Int.mul_nonneg (Int.le_of_lt KK) (Int.mul_nonneg hr (Data.mul_le' hy0 hu))
    have g3 := Int.mul_nonneg (Int.le_of_lt KK) (Int.mul_nonneg hr (Data.mul_le' hy0 hy0'))
    have g4 := Int.mul_nonneg (Int.le_of_lt KK) (Data.mul_le' (sq_nonneg' y0) hβ)
    have g5 := Int.mul_nonneg (Int.le_of_lt KK) t5
    exact root (C := 1000000) (c := 3240) (by omega) (by omega) (by omega) (cancel hb (by grind))
  have hy3 : 5 * (K * y2) ≤ a := by
    rcases Int.le_total r h with hc | hc
    · have g1 := key (4 * h * (u * y2)) (by unfold pen; grind)
      have g2 := Int.mul_nonneg (Int.le_of_lt KK) (Int.mul_nonneg hh (Data.mul_le' hy2 hu))
      have g3 := Int.mul_nonneg (Int.le_of_lt KK) (Int.mul_nonneg hh (Data.mul_le' hy2 hy2'))
      have g4 := Int.mul_nonneg (Int.le_of_lt KK) (Data.mul_le' (sq_nonneg' y2) (show b ≤ 4 * h by omega))
      have := root (C := 1000000) (c := 6480) (t := 10) (w := K * y2) (a := a) (by omega) (by omega) (by omega) (cancel hb (by grind))
      have := Int.mul_nonneg (show 0 ≤ K by omega) hy2
      omega
    · have g1 := key (2 * r * ((y2 - k) * (y2 - k))) (by unfold pen; grind)
      have g4 := Int.mul_nonneg (Int.le_of_lt KK) (Data.mul_le' (sq_nonneg' (y2 - k)) (show b ≤ 4 * r by omega))
      have := root (C := 1000000) (c := 324) (t := 50) (w := K * (y2 - k)) (a := a) (by omega) (by omega) (by omega) (cancel hb (by grind))
      grind
  refine ⟨hk1, by grind, fun h8 => ?_, fun h8 => ?_⟩
  · have := hx1 h8; grind
  · have := hz1 h8; grind
theorem pen_id (d a b L h r u k a1 x y0 y2 z c n1 n2 e e' : Int) : 320 * (a * a * b) - L * pen h r u k x y0 y2 z =
      L * (2 * (c + (n1 * (3 * a) + n2 * (3 * a))) + 4 * (e * (2 * a) + e' * (2 * b)) * (3 * a) -
        (h * (u * u) + h * (a1 * a1) + h * ((3 * a - d - u - k - a1) * (3 * a - d - u - k - a1)) + (h + r) * (k * k) + r * (u * u) + r * (a1 * a1) + r * ((3 * a - d - u - k - a1) * (3 * a - d - u - k - a1))
          + 2 * h * (x * x) + 2 * h * (y0 * y0) + 2 * r * (y2 * y2) + 2 * r * (z * z)
          + (2 * h * k - h - r) * u + (2 * (h + r) * k - h - r) * a1 + (2 * (h + r) * k - h - r) * (3 * a - d - u - k - a1) + (0 - h - r) * k
          + (4 * r * u) * y0 + (4 * h * u - 4 * r * k) * y2 + (0 - 4 * r * k) * z)) +
      L * (3 * (a * a * b) + 40 * (a * a) - 2 * c) + 43 * (a * a * (b - L)) + 6 * (a * (a * b - L * n1)) + 6 * (a * (a * b - L * n2)) + 24 * (a * a * (2 * b - L * e)) + 24 * (a * b * (2 * a - L * e')) +
      L * ((h + r) * ((u + k - a) * (u + k - a))) + L * ((h + r) * ((a1 - a) * (a1 - a))) + L * ((h + r) * ((3 * a - d - u - k - a1 - a) * (3 * a - d - u - k - a1 - a))) +
      3 * (a * a * (L * (h + r) + L + b - L * b)) + 7 * (a * (h + r) * (a - L)) + 7 * (a * a * (2 * b - (h + r))) + 6 * ((h + r) * k * (a - L * (u + k - a))) + 10 * (a * k * (2 * b - (h + r))) + 20 * (a * b * (2 * a - k)) +
      2 * (L * (a * (h + r) * (2 - d))) + 2 * (L * ((h + r) * k * (2 - d))) + 4 * ((h + r) * k * (a - L)) + L * ((h + r) * d) + 112 * (a * a * b) := by
  unfold pen
  grind
theorem pen_bound {d a b L h r u k a1 a2 x y0 y2 z c n1 n2 e e' : Int}
    (hL : 0 ≤ L) (ha : L ≤ a) (hb : L ≤ b) (hh : 0 ≤ h) (hr : 0 ≤ r) (_ : 0 ≤ u) (hk : 0 ≤ k)
    (hd : 0 ≤ d) (hd2 : d ≤ 2) (hA : u + k + a1 + a2 = 3 * a - d) (hα : L * (u + k - a) ≤ a) (hα2 : u + k ≤ 2 * a)
    (hβ : L * b ≤ L * (h + r) + L + b) (hβ2 : h + r ≤ 2 * b)
    (hc : 2 * c ≤ 3 * (a * a * b) + 40 * (a * a)) (h1 : L * n1 ≤ a * b) (h2 : L * n2 ≤ a * b) (he : L * e ≤ 2 * b) (he' : L * e' ≤ 2 * a)
    (hm : h * (u * u) + h * (a1 * a1) + h * (a2 * a2) + (h + r) * (k * k) + r * (u * u) + r * (a1 * a1) + r * (a2 * a2)
      + 2 * h * (x * x) + 2 * h * (y0 * y0) + 2 * r * (y2 * y2) + 2 * r * (z * z)
      + (2 * h * k - h - r) * u + (2 * (h + r) * k - h - r) * a1 + (2 * (h + r) * k - h - r) * a2 + (0 - h - r) * k
      + (4 * r * u) * y0 + (4 * h * u - 4 * r * k) * y2 + (0 - 4 * r * k) * z ≤
      2 * (c + (n1 * (3 * a) + n2 * (3 * a))) + 4 * (e * (2 * a) + e' * (2 * b)) * (3 * a)) :
    L * pen h r u k x y0 y2 z ≤ 320 * (a * a * b) := by
  have a0 : 0 ≤ a := Int.le_trans hL ha
  have b0 : 0 ≤ b := Int.le_trans hL hb
  have β0 : 0 ≤ h + r := Int.add_nonneg hh hr
  have aa := Int.mul_nonneg a0 a0
  have ab := Int.mul_nonneg a0 b0
  have m0 := Data.mul_le' hL hm
  have m1 := Data.mul_le' hL hc
  have m2 := Data.mul_le' aa hb
  have m3 := Data.mul_le' a0 h1
  have m4 := Data.mul_le' a0 h2
  have m5 := Data.mul_le' aa he
  have m6 := Data.mul_le' ab he'
  have m7 := Int.mul_nonneg hL (Int.mul_nonneg β0 (sq_nonneg' (u + k - a)))
  have m8 := Int.mul_nonneg hL (Int.mul_nonneg β0 (sq_nonneg' (a1 - a)))
  have m9 := Int.mul_nonneg hL (Int.mul_nonneg β0 (sq_nonneg' (a2 - a)))
  have m10 := Data.mul_le' aa hβ
  have m11 := Data.mul_le' (Int.mul_nonneg a0 β0) ha
  have m12 := Data.mul_le' aa hβ2
  have m13 := Data.mul_le' (Int.mul_nonneg β0 hk) hα
  have m14 := Data.mul_le' (Int.mul_nonneg a0 hk) hβ2
  have m15 : 0 ≤ a * b * (2 * a - k) := Data.mul_le' ab (show k ≤ 2 * a by omega)
  have m16 := Int.mul_nonneg aa b0
  -- the terms with `d`
  have n1' := Int.mul_nonneg hL (Int.mul_nonneg (Int.mul_nonneg a0 β0) (by omega : 0 ≤ 2 - d))
  have n2' := Int.mul_nonneg hL (Int.mul_nonneg (Int.mul_nonneg β0 hk) (by omega : 0 ≤ 2 - d))
  have n3' := Data.mul_le' (Int.mul_nonneg β0 hk) ha
  have n4' := Int.mul_nonneg hL (Int.mul_nonneg β0 hd)
  obtain rfl : a2 = 3 * a - d - u - k - a1 := by omega
  have id := pen_id d a b L h r u k a1 x y0 y2 z c n1 n2 e e'
  omega
end BookCrossing.Stable.Star
