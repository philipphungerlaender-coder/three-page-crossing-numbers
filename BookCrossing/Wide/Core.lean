import BookCrossing.Wide.Both
/-!
# The lower bound for arbitrarily large `n`

`Cor.core`: a drawing with two missing vertices in one group of the first part has at least `U - b² / (2 a) - C (b + b² / a²)` crossings, where `U` belongs to the construction. The sizes of the groups of the second part are arbitrary; the words of the first part pay for them.
If the drawing has almost as few crossings, then there are no pairs of vertices in the wrong order (for `b ≤ 4 a²`), the surplus is small, and there are about `b / (2 a)` special edges at both corners. This is used in `Square/First.lean`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- `10 ^ 24` -/
local notation "𝓔" => (1000000000000000000000000 : Int)

/-! ## Numbers -/
theorem sq_abs {x W : Int} (h1 : -W ≤ x) (h2 : x ≤ W) : x * x ≤ W * W := by
  have := Int.mul_nonneg (by omega : 0 ≤ W - x) (by omega : 0 ≤ W + x)
  grind
/-- the sizes of the groups of the second part -/
theorem size_num {a k l x y z μ τ β : Int} (ha : 1000 ≤ a) (hk : 0 ≤ k) (hl : 0 ≤ l) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (m1 : -x ≤ μ) (m2 : μ ≤ 2 + y + z) (t1 : -y ≤ τ) (t2 : τ ≤ 2 + x + z) (b1 : -z ≤ β) (b2 : β ≤ 2 + x + y) :
    64 * ((a - 1) * (k * y + l * x)) + 64 * ((a - 2) * ((k + l) * β)) + 32 * (μ * μ + τ * τ + β * β) ≤
      7 * (y * (y + 1) * (a * (a - 1)) + x * (x + 1) * (a * (a - 1))) + 8 * (z * (z + 1) * ((a - 2) * (a - 3))) + 128 * (a * (k + l)) + 4096 * ((k + l) * (k + l)) + 1536 := by
  have xx := mul_self_nonneg x
  have yy := mul_self_nonneg y
  have zz := mul_self_nonneg z
  -- the squares of the sizes
  have s1 := sq_abs (x := μ) (W := 2 + x + y + z) (by omega) (by omega)
  have s2 := sq_abs (x := τ) (W := 2 + x + y + z) (by omega) (by omega)
  have s3 := sq_abs (x := β) (W := 2 + x + y + z) (by omega) (by omega)
  have s4 : (2 + x + y + z) * (2 + x + y + z) ≤ 16 + 4 * (x * x) + 4 * (y * y) + 4 * (z * z) := by
    have h1 := mul_self_nonneg (2 - x)
    have h2 := mul_self_nonneg (2 - y)
    have h3 := mul_self_nonneg (2 - z)
    have h4 := mul_self_nonneg (x - y)
    have h5 := mul_self_nonneg (x - z)
    have h6 := mul_self_nonneg (y - z)
    grind
  -- the special edges
  have K0 : 0 ≤ k + l := by omega
  have aK := Int.mul_nonneg (by omega : 0 ≤ a) K0
  have e1 : (a - 1) * (k * y + l * x) ≤ a * (k + l) * (x + y) := by
    have h1 := Int.mul_nonneg (by omega : 0 ≤ a) (Int.add_nonneg (Int.mul_nonneg hk hx) (Int.mul_nonneg hl hy))
    have h2 := Int.add_nonneg (Int.mul_nonneg hk hy) (Int.mul_nonneg hl hx)
    grind
  have e2 : (a - 2) * ((k + l) * β) ≤ a * (k + l) * (2 + x + y) := by
    have h1 := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left b2 K0) (by omega : 0 ≤ a - 2)
    have h2 := Int.mul_nonneg K0 (by omega : 0 ≤ 2 + x + y)
    have h3 := Int.mul_le_mul_of_nonneg_right (by omega : a - 2 ≤ a) h2
    have h4 : a * ((k + l) * (2 + x + y)) = a * (k + l) * (2 + x + y) := (Int.mul_assoc _ _ _).symm
    omega
  have e3 : ∀ x : Int, 128 * (a * (k + l) * x) ≤ 2 * (a * a * (x * x)) + 2048 * ((k + l) * (k + l)) := fun x => by
    have := mul_self_nonneg (a * x - 32 * (k + l))
    grind
  have e3x := e3 x
  have e3y := e3 y
  -- the words
  have aa := Int.mul_le_mul_of_nonneg_right ha (by omega : 0 ≤ a)
  have w : ∀ x T : Int, 0 ≤ x → 6 * (a * a) ≤ T → 6 * (a * a * (x * x)) ≤ x * (x + 1) * T := fun x T h1 h2 => by
    have h3 := Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg h1 (by omega : 0 ≤ x + 1))
    have h4 := Int.mul_nonneg (by omega : 0 ≤ a * a) h1
    grind
  have w1 := w y (7 * (a * (a - 1))) hy (by grind)
  have w2 := w x (7 * (a * (a - 1))) hx (by grind)
  have w3 := w z (8 * ((a - 2) * (a - 3))) hz (by grind)
  have w4 := Int.mul_le_mul_of_nonneg_right (by omega : 384 ≤ a * a) xx
  have w5 := Int.mul_le_mul_of_nonneg_right (by omega : 384 ≤ a * a) yy
  have w6 := Int.mul_le_mul_of_nonneg_right (by omega : 384 ≤ a * a) zz
  have f1 : a * (k + l) * (x + y) = a * (k + l) * x + a * (k + l) * y := Int.mul_add _ _ _
  have f2 : a * (k + l) * (2 + x + y) = 2 * (a * (k + l)) + a * (k + l) * x + a * (k + l) * y := by grind
  have f3 : y * (y + 1) * (7 * (a * (a - 1))) = 7 * (y * (y + 1) * (a * (a - 1))) := Int.mul_left_comm _ _ _
  have f4 : x * (x + 1) * (7 * (a * (a - 1))) = 7 * (x * (x + 1) * (a * (a - 1))) := Int.mul_left_comm _ _ _
  have f5 : z * (z + 1) * (8 * ((a - 2) * (a - 3))) = 8 * (z * (z + 1) * ((a - 2) * (a - 3))) := Int.mul_left_comm _ _ _
  rw [f1] at e1
  rw [f2] at e2
  rw [f3] at w1
  rw [f4] at w2
  rw [f5] at w3
  omega
/-- the numbers of special edges; `S` is the surplus and `W` is the cost of the pairs in the wrong order -/
theorem special_num {a b k l R T C S W : Int} (ha : 1 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k) (hl : 0 ≤ l) (kl : k + l ≤ R) (aR : a * R ≤ 6000 * b) (hW : 0 ≤ W)
    (h : 32 * T + 112 * W + 16 * S + 128 * ((a - 1) * (k * k + l * l)) - 128 * ((k + l) * b) ≤ 128 * C + 4915251200 * (k * k + l * l) + 256 * (a * (k + l)) + 8192 * ((k + l) * (k + l)) + 3072) :
    a * a * (2 * T + 6 * W + S) + 2 * (a * ((2 * (a * k) - b) * (2 * (a * k) - b) + (2 * (a * l) - b) * (2 * (a * l) - b))) ≤
      8 * (a * a * C) + 4 * (a * (b * b)) + 12000000000000000 * (b * b + a * a * b) + 192 * (a * a) := by
  have R0 : 0 ≤ R := by omega
  have k1 := Int.mul_le_mul kl kl (by omega) R0
  have k2 := Int.mul_nonneg hk hl
  have e1 : (k + l) * (k + l) = k * k + l * l + 2 * (k * l) := by grind
  have aRR := Int.mul_le_mul aR aR (Int.mul_nonneg (by omega) R0) (by omega)
  have aa := Int.mul_nonneg (by omega : 0 ≤ a) (by omega : 0 ≤ a)
  -- everything times `a²`
  have m := Int.mul_le_mul_of_nonneg_left h aa
  have w := Int.mul_nonneg aa hW
  have r1 := Int.mul_le_mul_of_nonneg_left (by omega : k * k + l * l ≤ R * R) aa
  have r2 := Int.mul_le_mul_of_nonneg_left k1 aa
  have r3 := Int.mul_le_mul_of_nonneg_left kl (Int.mul_nonneg aa (by omega : 0 ≤ a))
  have r4 := Int.mul_le_mul_of_nonneg_left aR aa
  have f1 : a * R * (a * R) = a * a * (R * R) := by grind
  have f2 : 6000 * b * (6000 * b) = 36000000 * (b * b) := by grind
  rw [f1, f2] at aRR
  have f3 : a * a * (6000 * b) = 6000 * (a * a * b) := Int.mul_left_comm _ _ _
  have f4 : a * a * a * R = a * a * (a * R) := Int.mul_assoc _ _ _
  rw [f3] at r4
  rw [f4] at r3
  have f5 : a * a * (32 * T + 112 * W + 16 * S + 128 * ((a - 1) * (k * k + l * l)) - 128 * ((k + l) * b)) =
      32 * (a * a * T) + 112 * (a * a * W) + 16 * (a * a * S) + 32 * (a * ((2 * (a * k) - b) * (2 * (a * k) - b) + (2 * (a * l) - b) * (2 * (a * l) - b))) - 64 * (a * (b * b)) - 128 * (a * a * (k * k + l * l)) := by grind
  have f6 : a * a * (128 * C + 4915251200 * (k * k + l * l) + 256 * (a * (k + l)) + 8192 * ((k + l) * (k + l)) + 3072) =
      128 * (a * a * C) + 4915251200 * (a * a * (k * k + l * l)) + 256 * (a * a * a * (k + l)) + 8192 * (a * a * ((k + l) * (k + l))) + 3072 * (a * a) := by grind
  have f7 : a * a * (2 * T + 6 * W + S) = 2 * (a * a * T) + 6 * (a * a * W) + a * a * S := by grind
  rw [f5, f6] at m
  rw [f7]
  have bb := mul_self_nonneg b
  have ab := Int.mul_nonneg aa hb
  omega

section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int} {p s : Fin m}
/-- **Two vertices are missing in one group of the first part.** On the left side there are also the cost of the pairs of vertices in the wrong order, the surplus `SP`, and how far the numbers `k` and `l` of the special edges are away from `b / (2 a)`. -/
theorem Cor.core (h : Cor R L a b D sb sa c μ τ β p s) (aR : a * R ≤ 6000 * b) {k l : Int} (hk : k = ct (OS D sb sa p)) (hl : l = ct (OS (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s)) :
    a * a * (2 * (tri a (3 * a - m) * tri b (3 * b - n)) + 6 * (su fun q => su fun p => bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p) + SP D sb sa a b c) +
        2 * (a * ((2 * (a * k) - b) * (2 * (a * k) - b) + (2 * (a * l) - b) * (2 * (a * l) - b))) ≤
      8 * (a * a * (crossings D : Int)) + 4 * (a * (b * b)) + 12000000000000000 * (b * b + a * a * b) + 192 * (a * a) := by
  have hN := h.near
  have ix := mir_index h.hc
  have sz := h.drw.reg.sizes
  have r4 := h.drw.reg.r4
  have hm := h.drw.hm
  have hn := h.drw.hn
  have hn2 := h.drw.hn2
  obtain ⟨k0, l0, kl⟩ := h.kl
  rw [← hk] at k0 kl
  rw [← hl] at l0 kl
  have st := h.star hk hl
  have ce := h.cells_two (k := 2 * k) (l := 2 * l) (K := 2 * R) (by omega) (by omega) (by omega) (by rw [Int.mul_left_comm]; omega)
  have W0 := hN.swap_pos (by omega) (by omega) hn (by omega) (by omega)
  -- the sizes of the groups
  have w1 := h.sxa_two
  have w2 := h.mir.sxa_two
  rw [mir_SXA hN (pl_lt _ _), ix.2.1] at w2
  have w3 : pos (-β) * (pos (-β) + 1) * ((a - 2) * (a - 3)) ≤ SXA D sb sa b c := h.sxa_ge
  have co := h.corr_eq
  have sm := h.sum
  have num := size_num (a := a) (k := k) (l := l) (x := pos (-μ)) (y := pos (-τ)) (z := pos (-β)) (μ := μ) (τ := τ) (β := β) (by omega) k0 l0 (pos_nonneg _) (pos_nonneg _) (pos_nonneg _)
    (by unfold pos; omega) (by unfold pos; omega) (by unfold pos; omega) (by unfold pos; omega) (by unfold pos; omega) (by unfold pos; omega)
  -- the other terms are not negative
  have X0 := XT_nonneg (D := D) (sb := sb) (sa := sa) (a := a) (c := c) (p := p)
  have X0' := XT_nonneg (D := Stable.mir D) (sb := fun v => 6 - sb v) (sa := fun s => 6 - sa s) (a := a) (c := 2 - c) (p := s)
  have Y0 := XY_nonneg (D := D) (sb := sb) (sa := sa) (c := c)
  have Y0' := XY_nonneg (D := Stable.mir D) (sb := fun v => 6 - sb v) (sa := fun s => 6 - sa s) (c := 2 - c)
  have y0 := SXB_nonneg (D := D) (sb := sb) (sa := sa) a (pl c 2)
  have y1 := SQR_nonneg (D := D) (sb := sb) (sa := sa) c
  have y2 := SQR_nonneg (D := D) (sb := sb) (sa := sa) (pl c 1)
  have y3 := SQL_nonneg (D := D) (sb := sb) (sa := sa) c
  have y4 := SQL_nonneg (D := D) (sb := sb) (sa := sa) (pl c 2)
  have y5 := SQR_nonneg (D := D) (sb := sb) (sa := sa) (pl c 2)
  have y6 := SQL_nonneg (D := D) (sb := sb) (sa := sa) (pl c 1)
  have m0 := Int.mul_nonneg k0 l0
  -- the special edges
  have g1 : ∀ k σ : Int, k * (V0 a b β + σ * (a - 1)) + (a - 1) * (k * k - k) - k * (pos σ * (a - 1)) = (a - 1) * (k * k) - k * b - (a - 1) * (k * pos (-σ)) - (a - 2) * (k * β) := fun k σ => by
    have e : pos σ = σ + pos (-σ) := by unfold pos; omega
    rw [e]
    unfold V0; grind
  have g2 := g1 k τ
  have g3 := g1 l μ
  have f1 : ((a : Int) - 1) * (k * k + l * l) = (a - 1) * (k * k) + (a - 1) * (l * l) := Int.mul_add _ _ _
  have f2 : ((a : Int) - 1) * (k * pos (-τ) + l * pos (-μ)) = (a - 1) * (k * pos (-τ)) + (a - 1) * (l * pos (-μ)) := Int.mul_add _ _ _
  have f3 : ((a : Int) - 2) * ((k + l) * β) = (a - 2) * (k * β) + (a - 2) * (l * β) := by grind
  have f4 : (k + l) * (b : Int) = k * b + l * b := Int.add_mul _ _ _
  have f5 : ∀ x y : Int, 2 * x * y = 2 * (x * y) := fun x y => Int.mul_assoc _ _ _
  have f6 : ∀ x : Int, 2 * x * (2 * x) = 4 * (x * x) := fun x => by grind
  rw [f6, f6, f5, f5, f5, f5] at ce
  rw [f2, f3] at num
  have e0 : SP D sb sa a b c = SXB D sb sa a (pl c 2) + (SXA D sb sa b c + SXA D sb sa b (pl c 1) + SXA D sb sa b (pl c 2)) +
    4 * ((SQR D sb sa c + SQR D sb sa (pl c 1) + SQR D sb sa (pl c 2)) + (SQL D sb sa c + SQL D sb sa (pl c 1) + SQL D sb sa (pl c 2))) := rfl
  refine special_num (k := k) (l := l) (R := R) (by omega) (by omega) k0 l0 kl aR W0 ?_
  rw [f1, f4]
  have x1 := SXA_nonneg (D := D) (sb := sb) (sa := sa) b (pl c 1)
  have x2 := SXA_nonneg (D := D) (sb := sb) (sa := sa) b (pl c 2)
  omega
end
end BookCrossing.Stable
