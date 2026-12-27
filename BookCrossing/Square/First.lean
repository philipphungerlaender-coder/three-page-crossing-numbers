import BookCrossing.Wide.Core
import BookCrossing.Wide.Even
/-!
# Drawings that are better than the formula

`Btr` means that a drawing is better than the formula, in a coarse form. Then two vertices are missing in one group of the first part (`Drw.even`), and `Cor.core` leaves little room (`Cor.room`). As long as `b ≤ 3 a²`, there is no pair of vertices in the wrong order (`Cor.no_swap`).
The numbers `k` and `l` of the special edges are close to `b / (2 a)`, and the surplus is small against `a b` (`Cor.first`).
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- `10 ^ 24` -/
local notation "𝓔" => (1000000000000000000000000 : Int)

/-- the drawing with `C` crossings is better than the formula, in a coarse form; `T` is four times the number of crossings of the construction -/
def Btr (a b : Nat) (C T : Int) : Prop := ∀ q : Nat, 2 * ((a : Int) * q) ≤ b → 4 * C + 4 * (((b : Int) - a) * (q + q) - (a - 1) * (q * q - q + q * q - q) - q * q) < T
theorem Btr.zero {a b : Nat} {C T : Int} (h : Btr a b C T) : 4 * C < T := by
  have h1 := h 0 (by simp)
  simp only [Int.natCast_zero, Int.mul_zero, Int.sub_zero, Int.add_zero] at h1
  exact h1
/-- the numbers for `Drw.even` -/
theorem even_best {a b T C w k : Int} (a0 : 1 ≤ a) (hb : 4 * a ≤ b) (h : a * (2 * T) ≤ a * (8 * C) + b * b) (k1 : 2 * (a * k) ≤ b) (k2 : b ≤ 2 * (a * k) + 2 * a) (k0 : 0 ≤ k)
    (hw : (b - a) * (k + k) - (a - 1) * (k * k - k + k * k - k) - k * k ≤ w) : T ≤ 4 * C + 4 * w := by
  have w1 : k * b ≤ 2 * w := by
    have p1 := Int.mul_le_mul_of_nonneg_left k1 k0
    have p2 := Int.mul_le_mul_of_nonneg_left (by omega : 4 ≤ b) k0
    have p3 := mul_self_nonneg k
    have e1 : k * (2 * (a * k)) = 2 * (a * (k * k)) := by grind
    have e2 : (b - a) * (k + k) - (a - 1) * (k * k - k + k * k - k) - k * k = 2 * (k * b) - 2 * (a * (k * k)) + k * k - 2 * k := by grind
    rw [e1] at p1
    rw [e2] at hw
    omega
  refine Int.le_of_mul_le_mul_left (a := a) ?_ (by omega)
  have q8 := Int.mul_le_mul_of_nonneg_left (by omega : b ≤ 4 * (a * k)) (by omega : 0 ≤ b)
  have q10 := Int.mul_le_mul_of_nonneg_left w1 (by omega : 0 ≤ a)
  have e9 : b * (4 * (a * k)) = 4 * (a * (k * b)) := by grind
  have e11 : a * (2 * T) = 2 * (a * T) := Int.mul_left_comm _ _ _
  have e12 : a * (2 * w) = 2 * (a * w) := Int.mul_left_comm _ _ _
  have e13 : a * (4 * C + 4 * w) = 4 * (a * C) + 4 * (a * w) := by grind
  have e14 : a * (8 * C) = 8 * (a * C) := Int.mul_left_comm _ _ _
  rw [e9] at q8
  rw [e11, e14] at h
  rw [e12] at q10
  rw [e13]
  omega
/-- the numbers for `Cor.room`; `X` is what the drawing costs more than necessary, and `E` is the error term -/
theorem room_num {a b T C w q X E : Int} (ha : 0 < a) (h1 : 2 * (a * q) ≤ b) (h2 : b ≤ 2 * (a * q) + 2 * a) (B : 4 * C + 4 * w < T) (hw : 2 * (q * b) - 2 * (a * (q * q)) ≤ w)
    (h : 2 * (a * a * T) + X ≤ 8 * (a * a * C) + 4 * (a * (b * b)) + E) : X ≤ 16 * (a * a * a) + E := by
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
  have k1 := Int.mul_le_mul_of_nonneg_left quad (by omega : 0 ≤ a)
  have k2 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt B) (Int.le_of_lt (Int.mul_pos ha ha))
  have e1 : a * (2 * (b * b) - 8 * (a * a)) = 2 * (a * (b * b)) - 8 * (a * a * a) := by grind
  have e2 : a * a * (4 * C + 4 * w) = 4 * (a * a * C) + a * (a * (4 * w)) := by grind
  rw [e1] at k1
  rw [e2] at k2
  omega
/-- the numbers for `Cor.no_swap`; `W` is the cost of the pairs in the wrong order -/
theorem swap_num {a b W : Int} (ha : 𝓔 ≤ a) (hab : a ≤ b) (h5 : b ≤ 3 * (a * a)) (hW : a * b ≤ 2 * W)
    (h : 6 * (a * a * W) ≤ 16 * (a * a * a) + (12000000000000000 * (b * b + a * a * b) + 192 * (a * a))) : False := by
  have aa := Int.mul_pos (by omega : 0 < a) (by omega : 0 < a)
  have aab := Int.mul_nonneg (Int.le_of_lt aa) (by omega : 0 ≤ b)
  have k3 := Int.mul_le_mul_of_nonneg_left hW (Int.le_of_lt aa)
  have k4 := Int.mul_le_mul_of_nonneg_right ha aab
  have k5 := Int.mul_le_mul_of_nonneg_left hab (Int.le_of_lt aa)
  have k6 := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ b) (Int.le_of_lt aa)
  have k7 := Int.mul_le_mul_of_nonneg_right h5 (by omega : 0 ≤ b)
  have e3 : a * a * (a * b) = a * (a * a * b) := by grind
  have e4 : a * a * (2 * W) = 2 * (a * a * W) := Int.mul_left_comm _ _ _
  have e6 : 3 * (a * a) * b = 3 * (a * a * b) := Int.mul_assoc _ _ _
  rw [e3, e4] at k3
  rw [e6] at k7
  omega
/-- the numbers for `Cor.first` -/
theorem first_bound {a b x Y : Int} (hx : 1 ≤ x) (ax : 1000000000000000000 * (x * x) ≤ a) (bx : 1000000000000000000 * (x * x) * a ≤ b)
    (h : a * Y ≤ 16 * (a * a * a) + (12000000000000000 * (b * b + a * a * b) + 192 * (a * a))) : x * x * Y ≤ b * b := by
  have xx := Int.mul_pos (by omega : 0 < x) (by omega : 0 < x)
  have a0 : 0 < a := by omega
  have ab : a ≤ b := Int.le_trans (by have := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ 1000000000000000000 * (x * x)) (Int.le_of_lt a0); omega) bx
  refine Int.le_of_mul_le_mul_left (a := a) ?_ a0
  have k := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt xx)
  have bb := mul_self_nonneg b
  have abb := Int.mul_nonneg (Int.le_of_lt a0) (by omega : 0 ≤ b)
  have p1 := Int.mul_le_mul_of_nonneg_right ax bb
  have p2 := Int.mul_le_mul_of_nonneg_right bx abb
  have p3 := Int.mul_le_mul_of_nonneg_left ab (Int.mul_nonneg (Int.le_of_lt xx) (mul_self_nonneg a))
  have p4 := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ b) (Int.mul_nonneg (Int.le_of_lt xx) (mul_self_nonneg a))
  have e1 : x * x * (a * Y) = a * (x * x * Y) := Int.mul_left_comm _ _ _
  have e2 : x * x * (16 * (a * a * a) + (12000000000000000 * (b * b + a * a * b) + 192 * (a * a))) =
      16 * (x * x * (a * a) * a) + 12000000000000000 * (x * x * (b * b)) + 12000000000000000 * (x * x * (a * a) * b) + 192 * (x * x * (a * a)) := by grind
  have e3 : 1000000000000000000 * (x * x) * (b * b) = 1000000000000000000 * (x * x * (b * b)) := Int.mul_assoc _ _ _
  have e4 : 1000000000000000000 * (x * x) * a * (a * b) = 1000000000000000000 * (x * x * (a * a) * b) := by grind
  have e5 : b * (a * b) = a * (b * b) := Int.mul_left_comm _ _ _
  rw [e1, e2] at k
  rw [e3] at p1
  rw [e4, e5] at p2
  have u0 := Int.mul_nonneg (Int.le_of_lt a0) bb
  omega
/-- from squares to numbers -/
theorem sq_root {x y b : Int} (hb : 0 ≤ b) (h : x * x * (y * y) ≤ b * b) : x * y ≤ b := by
  refine Int.not_lt.1 fun g => ?_
  have := Int.mul_le_mul (by omega : b + 1 ≤ x * y) (by omega : b + 1 ≤ x * y) (by omega) (by omega)
  have e : x * y * (x * y) = x * x * (y * y) := by grind
  have e' : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by grind
  omega

section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int} {p s : Fin m}
/-- **No two vertices are missing in one group of the first part.** Then the drawing is not better than the formula. -/
theorem Drw.even (h : Drw R L a b D sb sa) (r3 : 1000 * (a : Int) ≤ b) (ei : ∀ i, i < 3 → -1 ≤ dev (ga sa) a i) (aR : a * R ≤ 6000 * b) (B : Btr a b (crossings D) (tri a (3 * a - m) * tri b (3 * b - n))) : False := by
  have z := h.reg.sizes
  -- the best number of wrong edges
  have k0 := Nat.div_add_mod b (2 * a)
  have k1 := Nat.mod_lt b (by omega : 2 * a > 0)
  generalize b / (2 * a) = q at k0
  have k2 : ((2 * a * q : Nat) : Int) = 2 * (a * q) := by push_cast; exact Int.mul_assoc _ _ _
  exact absurd (B q (by omega)) (Int.not_lt.2 (even_best (k := q) (by omega) (by omega) (h.even_low ei aR) (by omega) (by omega) (by omega) (Int.le_refl _)))
/-- **There is not much room** for a drawing that is better than the formula. -/
theorem Cor.room (h : Cor R L a b D sb sa c μ τ β p s) (r3 : 1000 * (a : Int) ≤ b) (aR : a * R ≤ 6000 * b) (B : Btr a b (crossings D) (tri a (3 * a - m) * tri b (3 * b - n))) {k l : Int} (hk : k = ct (OS D sb sa p)) (hl : l = ct (OS (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s)) :
    a * a * (6 * (su fun q => su fun p => bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p) + SP D sb sa a b c) + 2 * (a * ((2 * (a * k) - b) * (2 * (a * k) - b) + (2 * (a * l) - b) * (2 * (a * l) - b))) ≤
      16 * ((a : Int) * a * a) + (12000000000000000 * (b * b + a * a * b) + 192 * (a * a)) := by
  have z := h.drw.reg.sizes
  have core := h.core aR hk hl
  -- the best number of special edges
  have g0 := Nat.div_add_mod b (2 * a)
  have g1 := Nat.mod_lt b (by omega : 2 * a > 0)
  have g3 : 2 ≤ b / (2 * a) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  generalize b / (2 * a) = q at g0 g3
  have g2 : ((2 * a * q : Nat) : Int) = 2 * (a * q) := by push_cast; exact Int.mul_assoc _ _ _
  have e2 : ((b : Int) - a) * (q + q) - (a - 1) * (q * q - q + q * q - q) - q * q = 2 * (q * b) - 2 * (a * (q * q)) + (q * (q - 2)) := by grind
  have g4 := Int.mul_nonneg (by omega : (0 : Int) ≤ q) (by omega : (0 : Int) ≤ q - 2)
  refine room_num (a := a) (b := b) (q := q) (by omega) (by omega) (by omega) (B q (by omega)) (by omega) ?_
  have e3 : ∀ t w s : Int, a * a * (2 * t + 6 * w + s) = 2 * (a * a * t) + a * a * (6 * w + s) := fun t w s => by grind
  rw [e3] at core
  omega
/-- **No pair is in the wrong order.** -/
theorem Cor.no_swap (h : Cor R L a b D sb sa c μ τ β p s) (r3 : 1000 * (a : Int) ≤ b) (aR : a * R ≤ 6000 * b) (h5 : (b : Int) ≤ 3 * (a * a)) (B : Btr a b (crossings D) (tri a (3 * a - m) * tri b (3 * b - n))) (q : Fin n) (t : Fin m) : IV D sb sa q t = false := by
  refine Bool.eq_false_iff.2 fun r => ?_
  have z := h.drw.reg.sizes
  have r4 := h.drw.reg.r4
  have hm := h.drw.hm
  -- the cost of this pair
  have sw : ∀ q t, IV D sb sa q t = true → (a : Int) * b ≤ 2 * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q t := h.near.swap (by omega) h.drw.hn (by omega) (by omega) (by omega)
  have k := su_ge2 (F := fun q p => bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p) (fun q p => bi_mul_nonneg fun r => by
    have := sw q p r
    have := Int.mul_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg b)
    omega) q t
  have k1 := sw q t r
  rw [r, bi_true (p := true) rfl, Int.one_mul] at k
  have room := h.room r3 aR B rfl rfl
  have sp := Int.mul_nonneg (mul_self_nonneg (a : Int)) (SP_nonneg (D := D) (sb := sb) (sa := sa) (a := a) (b := b) (c := c))
  have sq := Int.mul_nonneg (Int.natCast_nonneg a) (Int.add_nonneg (mul_self_nonneg (2 * (a * ct (OS D sb sa p)) - b)) (mul_self_nonneg (2 * (a * ct (OS (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s)) - b)))
  rw [Int.mul_add, Int.mul_left_comm _ 6] at room
  exact swap_num (W := su fun q => su fun p => bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p) z.1 (by omega) h5 (by omega) (by omega)
/-- **The first estimate** for a drawing that is better than the formula; `x` can be any large number -/
theorem Cor.first (h : Cor R L a b D sb sa c μ τ β p s) (aR : a * R ≤ 6000 * b) (B : Btr a b (crossings D) (tri a (3 * a - m) * tri b (3 * b - n))) {x : Int} (hx : 1 ≤ x) (ax : 1000000000000000000 * (x * x) ≤ a) (bx : 1000000000000000000 * (x * x) * a ≤ b)
    {k l : Int} (hk : k = ct (OS D sb sa p)) (hl : l = ct (OS (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s)) :
    x * (2 * (a * k) - b) ≤ b ∧ x * (2 * (a * l) - b) ≤ b ∧ x * x * (a * SP D sb sa a b c) ≤ b * b := by
  have z := h.drw.reg.sizes
  have r4 := h.drw.reg.r4
  have hm := h.drw.hm
  have xx := Int.mul_le_mul_of_nonneg_left hx (by omega : 0 ≤ x)
  have room := h.room (Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega : 1000 ≤ 1000000000000000000 * (x * x)) (by omega)) bx) aR B hk hl
  have w := Int.mul_nonneg (mul_self_nonneg (a : Int)) (Int.mul_nonneg (by decide : (0 : Int) ≤ 6) (h.near.swap_pos (by omega) (by omega) h.drw.hn (by omega) (by omega)))
  have sp := Int.mul_nonneg (mul_self_nonneg (a : Int)) (SP_nonneg (D := D) (sb := sb) (sa := sa) (a := a) (b := b) (c := c))
  have s1 := Int.mul_nonneg (Int.natCast_nonneg a) (mul_self_nonneg (2 * (a * k) - b))
  have s2 := Int.mul_nonneg (Int.natCast_nonneg a) (mul_self_nonneg (2 * (a * l) - b))
  rw [Int.mul_add, Int.mul_add (a : Int)] at room
  refine ⟨sq_root (by omega) (first_bound hx ax bx (by omega)), sq_root (by omega) (first_bound hx ax bx (by omega)), first_bound hx ax bx ?_⟩
  rw [← Int.mul_assoc]; omega
end
end BookCrossing.Stable
