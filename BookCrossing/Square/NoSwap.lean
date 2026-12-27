import BookCrossing.Square.Sharp
import BookCrossing.Square.Even
import BookCrossing.Wide.Main
/-!
# No pair of vertices is in the wrong order

`Close.no_swap`: a drawing that is better than the formula has no pair of vertices of different parts in the wrong order, as long as `b ≤ 3 a²`: each of these pairs would cost about `a b / 2`, and this is more than the difference to the upper bound for what all wrong edges save.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

/-- `10 ^ 24` -/
local notation "𝓔" => (1000000000000000000000000 : Int)

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- what a pair in the wrong order costs -/
theorem Close.jv_ge (h : Close L a b D sb sa) (hL : 1000 ≤ L) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (ha : 100 ≤ a) (hb : 100 ≤ b) {q : Fin n} {p : Fin m} (r : IV D sb sa q p = true) : 2 * ((a : Int) * b) ≤ JV D sb sa := by
  have ab := Int.mul_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg b)
  have k := su_ge2 (F := fun q p => bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p) (fun q p => bi_mul_nonneg fun r => by have := h.swap hm hn hL ha hb q p r; omega) q p
  have k1 := h.swap hm hn hL ha hb q p r
  rw [r, bi_true (p := true) rfl, Int.one_mul] at k
  unfold JV; omega
/-- the numbers for `Close.no_swap` -/
theorem swap_num {a b s T C w q J : Int} (ha : 1000 ≤ a) (hab : 1000 * a ≤ b) (h5 : b ≤ 3 * (a * a)) (s0 : 0 ≤ s) (s1 : 16 * (1 + s) ≤ a) (B : 4 * C + 4 * w < T) (hw : 2 * (q * b) - 2 * (a * (q * q)) ≤ w) (h1 : 2 * (a * q) ≤ b) (h2 : b ≤ 2 * (a * q) + 2 * a)
    (hJ : 2 * (a * b) ≤ J) (h : 16 * ((2 * a - 1 - s) * (T + J - 4 * C)) ≤ 16 * ((2 * b + (2 * a - 1 - s)) * (2 * b + (2 * a - 1 - s))) + 6 * (b * b)) : False := by
  have b0 : 0 ≤ b := by omega
  -- a lower bound for `w`
  have quad : 2 * (b * b) - 8 * (a * a) ≤ a * (4 * w) := by
    have p1 := Int.mul_le_mul_of_nonneg_left hw (by omega : 0 ≤ 4 * a)
    have p2 := Int.mul_le_mul (by omega : b - 2 * (a * q) ≤ 2 * a) (by omega : b - 2 * (a * q) ≤ 2 * a) (by omega) (by omega)
    have e1 : 4 * a * (2 * (q * b) - 2 * (a * (q * q))) = 2 * (b * b) - 2 * ((b - 2 * (a * q)) * (b - 2 * (a * q))) := by grind
    have e2 : 2 * a * (2 * a) = 4 * (a * a) := by grind
    have e3 : 4 * a * w = a * (4 * w) := by grind
    rw [e1, e3] at p1
    rw [e2] at p2
    omega
  -- the main inequality times `a`
  have k1 := Int.mul_le_mul_of_nonneg_left (by omega : 4 * w + 2 * (a * b) ≤ T + J - 4 * C) (by omega : 0 ≤ a)
  rw [Int.mul_add] at k1
  have aab : a * (2 * (a * b)) = 2 * (a * a * b) := by grind
  rw [aab] at k1
  have aa := Int.mul_pos (by omega : 0 < a) (by omega : 0 < a)
  have ab := Int.mul_nonneg (by omega : 0 ≤ a) b0
  have bb := mul_self_nonneg b
  have m1 := Int.mul_le_mul_of_nonneg_right hab b0
  have m2 := Int.mul_le_mul_of_nonneg_right h5 b0
  have m3 := Int.mul_le_mul_of_nonneg_right ha ab
  have m4 := Int.mul_le_mul_of_nonneg_left hab (by omega : 0 ≤ a)
  have e4 : 1000 * a * b = 1000 * (a * b) := Int.mul_assoc _ _ _
  have e5 : 3 * (a * a) * b = 3 * (a * a * b) := Int.mul_assoc _ _ _
  have e6 : a * (a * b) = a * a * b := (Int.mul_assoc _ _ _).symm
  have e7 : a * (1000 * a) = 1000 * (a * a) := Int.mul_left_comm _ _ _
  rw [e4] at m1
  rw [e5] at m2
  rw [e6] at m3
  rw [e7] at m4
  have pos1 : 0 ≤ T + J - 4 * C := by
    refine Int.not_lt.1 fun g => ?_
    have := Int.mul_nonneg (by omega : 0 ≤ a) (by omega : 0 ≤ -(T + J - 4 * C))
    rw [Int.mul_neg] at this
    omega
  -- replace `2 a - 1 - s` by a number that does not depend on `s`
  have k2 := Int.mul_le_mul_of_nonneg_right (by omega : 31 * a ≤ 16 * (2 * a - 1 - s)) pos1
  have e8 : 16 * (2 * a - 1 - s) * (T + J - 4 * C) = 16 * ((2 * a - 1 - s) * (T + J - 4 * C)) := Int.mul_assoc _ _ _
  have e9 : 31 * a * (T + J - 4 * C) = 31 * (a * (T + J - 4 * C)) := Int.mul_assoc _ _ _
  rw [e8, e9] at k2
  have k3 := Int.mul_le_mul (by omega : 2 * b + (2 * a - 1 - s) ≤ 2 * b + 2 * a) (by omega : 2 * b + (2 * a - 1 - s) ≤ 2 * b + 2 * a) (by omega) (by omega)
  have e10 : (2 * b + 2 * a) * (2 * b + 2 * a) = 4 * (b * b) + 8 * (a * b) + 4 * (a * a) := by grind
  rw [e10] at k3
  omega
/-- **No pair is in the wrong order.** -/
theorem Close.no_swap (h : Close L a b D sb sa) (hL : 𝓔 ≤ L) (ha : 𝓔 ≤ a) (hab : 𝓔 * a ≤ b) (h5 : (b : Int) ≤ 3 * (a * a)) (hm : m + 2 = 3 * a) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (hX : excess (ga sa) a = 0)
    (B : Btr a b (crossings D) (tri a (3 * a - m) * tri b (3 * b - n))) (q : Fin n) (p : Fin m) : IV D sb sa q p = false := by
  refine Bool.eq_false_iff.2 fun r => ?_
  have B0 := B.zero
  obtain ⟨s, s0, s1, s2⟩ := h.wide_swap (Q := 16) (by decide) (by omega) (by omega) (by omega) hn hn2 (by omega) (by omega) hX (by omega)
  have j := h.jv_ge (by omega) (by omega) hn (by omega) (by omega) r
  have g0 := Nat.div_add_mod b (2 * a)
  have g1 := Nat.mod_lt b (by omega : 2 * a > 0)
  have g3 : 2 ≤ b / (2 * a) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  generalize b / (2 * a) = k at g0 g3
  have g2 : ((2 * a * k : Nat) : Int) = 2 * (a * k) := by push_cast; exact Int.mul_assoc _ _ _
  have e2 : ((b : Int) - a) * (k + k) - (a - 1) * (k * k - k + k * k - k) - k * k = 2 * (k * b) - 2 * (a * (k * k)) + (k * (k - 2)) := by grind
  have g4 := Int.mul_nonneg (by omega : (0 : Int) ≤ k) (by omega : (0 : Int) ≤ k - 2)
  exact swap_num (a := a) (b := b) (q := k) (by omega) (by omega) h5 s0 (by omega) (B k (by omega)) (by omega) (by omega) (by omega) j s2
end
end BookCrossing.Stable
