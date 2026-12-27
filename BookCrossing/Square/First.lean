import BookCrossing.Square.Corners
import BookCrossing.Lower.Reduce
/-!
# The first estimate

If the drawing is better than the formula, the numbers `k` and `l` of the special edges are close to `b / (2 a)`, and the surplus is small against `a b` (`Cor.first`).
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int} {p s : Fin m}
/-- all words of the first part -/
theorem TA_eq (h : Close L a b D sb sa) (hc : c < 3) : TA b D sb sa = SXA D sb sa b c + SXA D sb sa b (pl c 1) + SXA D sb sa b (pl c 2) := by
  rw [rot3 (SXA D sb sa b) hc]
  unfold TA SXA
  rw [← su_add, ← su_add]
  refine su_congr fun s => ?_
  rw [← su_add, ← su_add]
  refine su_congr fun t => ?_
  rw [← Int.mul_add, ← Int.mul_add, ← Int.add_mul, ← Int.add_mul, three_groups (h.ga_lt s), Int.one_mul]
/-- **The losses at a corner** are at most one sixteenth of the words, up to small terms. -/
theorem Cor.loss_first (h : Cor R L a b D sb sa c μ τ β p s) {k S H : Int} (hk : 0 ≤ k) (hS : 1 ≤ S) (hkS : k ≤ S * S) (hH : 0 ≤ H) (hH' : ∀ j, j < 3 → -H ≤ dev (gb sb) b j) :
    16 * (k * NL D sb sa p) ≤ SXA D sb sa b c + SXA D sb sa b (pl c 1) + SXA D sb sa b (pl c 2) + 1152 * (k * k * S) + 16 * (k * (a * H)) := by
  have oa := ord_a (D := D) h.near.ra
  have k1 := loss_one oa h.near.ga_lt (Y := sigP b D sb sa) (fun _ => pos_nonneg _) p hk hS hkS
  have w := h.near.words_pay.2.2.1
  rw [TA_eq h.near h.hc] at w
  have k2 : NL D sb sa p ≤ (su fun w => bi (LA D sa p w) * sigP b D sb sa w) + H * (a - 1) := by
    rw [← h.rest]
    unfold NL rg
    rw [← su_smul, ← su_add]
    refine su_le fun t => ?_
    rw [Int.mul_comm H, ← Int.mul_add]
    refine Int.mul_le_mul_of_nonneg_left ?_ (bi_nonneg _)
    have := hH' (pl (ga sa t) 2) (pl_lt _ _)
    unfold sigP pos; omega
  have k3 := Int.mul_le_mul_of_nonneg_left k2 hk
  have k4 := Int.mul_nonneg hk hH
  have e : k * (H * (a - 1)) = k * (a * H) - k * H := by grind
  rw [Int.mul_add, e] at k3
  omega
end

/-! ## Numbers -/
/-- the number `w` in all cases -/
theorem w_any {m n a b : Nat} (hm : m + 2 = 3 * a) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (k l : Nat) : ((b : Int) - a) * (k + l) - (a - 1) * (k * k - k + l * l - l) - k * l ≤ w m n k l := by
  have ha : (1 : Int) ≤ a := by omega
  have g := w_low (n := n) (b := b) hm k l
  have p1 := Int.mul_nonneg (by omega : (0 : Int) ≤ a - 1) (by omega : (0 : Int) ≤ k)
  have p2 := Int.mul_nonneg (by omega : (0 : Int) ≤ a - 1) (by omega : (0 : Int) ≤ l)
  rcases (by omega : n = 3 * b ∨ n + 1 = 3 * b ∨ n + 2 = 3 * b) with r | r | r
  · have := g.1 r; grind
  · have := g.2.1 r; grind
  · have := g.2.2 r; grind
/-- the drawing with `C` crossings is better than the formula, in a coarse form; `T` is four times the number of crossings of the construction -/
def Btr (a b : Nat) (C T : Int) : Prop := ∀ q : Nat, 2 * ((a : Int) * q) ≤ b → 4 * C + 4 * (((b : Int) - a) * (q + q) - (a - 1) * (q * q - q + q * q - q) - q * q) < T
theorem Btr.of_w {m n a b : Nat} {C T : Int} (hm : m + 2 = 3 * a) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (h : ∀ k l : Nat, 4 * C + 4 * w m n k l < T) : Btr a b C T := fun q _ => by
  have h1 := h q q
  have h2 := w_any hm hn hn2 q q
  omega
theorem Btr.zero {a b : Nat} {C T : Int} (h : Btr a b C T) : 4 * C < T := by
  have h1 := h 0 (by simp)
  simp only [Int.natCast_zero, Int.mul_zero, Int.sub_zero, Int.add_zero] at h1
  exact h1
/-- the number `w` for `k = l` -/
theorem w_diag {m n a b : Nat} (hm : m + 2 = 3 * a) (k : Nat) :
    (n = 3 * b → w m n k k = 2 * ((k : Int) * b) - 2 * ((a - 1) * ((k : Int) * k)) - k * k + (bonus 0 k : Nat)) ∧
    (n + 1 = 3 * b → w m n k k = 2 * ((k : Int) * b) - 2 * ((a - 1) * ((k : Int) * k)) + 2 * ((a - 1) * (k : Int)) - 2 * k - k * k + (bonus 1 k : Nat)) ∧
    (n + 2 = 3 * b → 2 * ((k : Int) * b) - 2 * ((a - 1) * ((k : Int) * k)) + (a - 1) * (k : Int) - 2 * k - k * k + (bonus 0 k : Nat) ≤ w m n k k) := by
  have m3 : ((m / 3 : Nat) : Int) = a - 1 := by omega
  refine ⟨fun r => ?_, fun r => ?_, fun r => ?_⟩
  · have n3 : ((n / 3 : Nat) : Int) = b := by omega
    unfold w
    dsimp only
    rw [ite_eq_left (by omega), m3, n3, Nat.max_self]
    grind
  · have n3 : ((n / 3 : Nat) : Int) = b - 1 := by omega
    unfold w
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), m3, n3, Nat.max_self]
    grind
  · have n3 : ((n / 3 : Nat) : Int) = b - 1 := by omega
    unfold w
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_left (by omega), m3, n3]
    have := Int.ofNat_le.2 (Nat.le_max_right (bonus 1 k) (bonus 0 k))
    grind
/-- the difference of two quadratic functions with the same maximum -/
theorem quad_num {a b k l q : Int} (ha : 0 < a) (h1 : 2 * (a * q) ≤ b) (h2 : b ≤ 2 * (a * q) + 2 * a) :
    -(8 * a) ≤ 4 * (a * (k * k + l * l)) - 4 * ((k + l) * b) + 8 * (q * b) - 8 * (a * (q * q)) ∧
    (2 * (a * k) - b) * (2 * (a * k) - b) + (2 * (a * l) - b) * (2 * (a * l) - b) ≤ a * (4 * (a * (k * k + l * l)) - 4 * ((k + l) * b) + 8 * (q * b) - 8 * (a * (q * q))) + 8 * (a * a) := by
  have e : (2 * (a * k) - b) * (2 * (a * k) - b) + (2 * (a * l) - b) * (2 * (a * l) - b) = a * (4 * (a * (k * k + l * l)) - 4 * ((k + l) * b) + 8 * (q * b) - 8 * (a * (q * q))) + 2 * ((b - 2 * (a * q)) * (b - 2 * (a * q))) := by grind
  have m := Int.mul_le_mul (by omega : b - 2 * (a * q) ≤ 2 * a) (by omega : b - 2 * (a * q) ≤ 2 * a) (by omega) (by omega)
  have e2 : 2 * a * (2 * a) = 4 * (a * a) := by grind
  rw [e2] at m
  refine ⟨?_, by omega⟩
  have q1 := mul_self_nonneg (2 * (a * k) - b)
  have q2 := mul_self_nonneg (2 * (a * l) - b)
  refine Int.le_of_mul_le_mul_left (a := a) ?_ ha
  have e3 : a * -(8 * a) = -(8 * (a * a)) := by grind
  rw [e3]
  omega
/-- the numbers for `Cor.first` -/
theorem first_pass {a b k l R S H Q s SP X cr : Int} (ha : 1 ≤ a) (hb : 0 ≤ b) (hR : 1 ≤ R) (hS : 1 ≤ S) (hH : 1 ≤ H) (hs : 1 ≤ s) (hQ : Q = 4000000 * (s * s)) (hSP : 0 ≤ SP)
    (t1 : Q * a ≤ b) (t2 : a * R ≤ 6000 * b) (t3 : Q * (R * S) ≤ b) (t4 : Q * (a * H) ≤ b) (hcr : cr ≤ a * H)
    (quad : (2 * (a * k) - b) * (2 * (a * k) - b) + (2 * (a * l) - b) * (2 * (a * l) - b) ≤ a * X + 8 * (a * a))
    (h : 2 * X + SP ≤ 8 * (R * R) + 576 * (R * R * S) + 24 * (R * (a * H)) + 2 * cr) :
    s * (2 * (a * k) - b) ≤ b ∧ s * (b - 2 * (a * k)) ≤ b ∧ s * (2 * (a * l) - b) ≤ b ∧ s * (b - 2 * (a * l)) ≤ b ∧ s * s * (a * SP) ≤ b * b := by
  have ss := Int.mul_pos (by omega : 0 < s) (by omega : 0 < s)
  have Q0 : 0 < Q := by omega
  -- everything times `Q`
  have m1 := Int.mul_le_mul_of_nonneg_left h (Int.mul_nonneg (by omega : 0 ≤ Q) (by omega : 0 ≤ a))
  have m2 := Int.mul_le_mul_of_nonneg_left quad (by omega : 0 ≤ Q)
  have bb := mul_self_nonneg b
  have aR := Int.mul_nonneg (by omega : 0 ≤ a) (by omega : 0 ≤ R)
  have RS := Int.mul_nonneg (by omega : 0 ≤ R) (by omega : 0 ≤ S)
  have aH := Int.mul_nonneg (by omega : 0 ≤ a) (by omega : 0 ≤ H)
  have RS1 : R ≤ R * S := by have := Int.mul_le_mul_of_nonneg_left hS (by omega : 0 ≤ R); omega
  have aH1 : a ≤ a * H := by have := Int.mul_le_mul_of_nonneg_left hH (by omega : 0 ≤ a); omega
  have n1 := Int.mul_le_mul t2 (Int.le_trans (Int.mul_le_mul_of_nonneg_left RS1 (by omega)) t3) (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have n2 := Int.mul_le_mul t2 t3 (Int.mul_nonneg (by omega) RS) (by omega)
  have n3 := Int.mul_le_mul t2 t4 (Int.mul_nonneg (by omega) aH) (by omega)
  have n4 := Int.mul_le_mul_of_nonneg_left t4 hb
  have ab : a ≤ b := Int.le_trans (by have := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ Q) (by omega : 0 ≤ a); omega) t1
  have n5 := Int.mul_le_mul ab t1 (Int.mul_nonneg (by omega) (by omega)) hb
  have e1 : a * R * (Q * R) = Q * a * (R * R) := by grind
  have e2 : a * R * (Q * (R * S)) = Q * a * (R * R * S) := by grind
  have e3 : a * R * (Q * (a * H)) = Q * a * (R * (a * H)) := by grind
  have e4 : 6000 * b * b = 6000 * (b * b) := Int.mul_assoc _ _ _
  have e5 : a * (Q * a) = Q * (a * a) := by grind
  have e6 : Q * a * (8 * (R * R) + 576 * (R * R * S) + 24 * (R * (a * H)) + 2 * cr) = 8 * (Q * a * (R * R)) + 576 * (Q * a * (R * R * S)) + 24 * (Q * a * (R * (a * H))) + 2 * (Q * a * cr) := by grind
  have e7 : Q * a * (2 * X + SP) = 2 * (Q * (a * X)) + Q * (a * SP) := by grind
  have e8 : Q * (a * X + 8 * (a * a)) = Q * (a * X) + 8 * (Q * (a * a)) := by grind
  have n7 : Q * a * cr ≤ b * b := by
    have := Int.mul_le_mul_of_nonneg_left hcr (Int.mul_nonneg (by omega : 0 ≤ Q) (by omega : 0 ≤ a))
    have := Int.mul_le_mul_of_nonneg_right ab (Int.mul_nonneg (by omega : 0 ≤ Q) aH)
    have e9 : Q * a * (a * H) = a * (Q * (a * H)) := by grind
    omega
  rw [e1, e4] at n1
  rw [e2, e4] at n2
  rw [e3, e4] at n3
  rw [e5] at n5
  rw [e6, e7] at m1
  rw [e8] at m2
  have p1 := mul_self_nonneg (2 * (a * k) - b)
  have p2 := mul_self_nonneg (2 * (a * l) - b)
  have p3 := Int.mul_nonneg (by omega : 0 ≤ a) hSP
  have q1 := Int.mul_nonneg (by omega : 0 ≤ Q) p1
  have q2 := Int.mul_nonneg (by omega : 0 ≤ Q) p2
  have q3 := Int.mul_nonneg (by omega : 0 ≤ Q) p3
  rw [Int.mul_add] at m2
  have r1 : Q * ((2 * (a * k) - b) * (2 * (a * k) - b)) ≤ 4000000 * (b * b) := by omega
  have r2 : Q * ((2 * (a * l) - b) * (2 * (a * l) - b)) ≤ 4000000 * (b * b) := by omega
  have r3 : Q * (a * SP) ≤ 4000000 * (b * b) := by omega
  rw [hQ, Int.mul_assoc 4000000] at r1 r2 r3
  have fin : ∀ x : Int, s * s * (x * x) ≤ b * b → s * x ≤ b := fun x hx => by
    refine Int.not_lt.1 fun g => ?_
    have := Int.mul_le_mul (by omega : b + 1 ≤ s * x) (by omega : b + 1 ≤ s * x) (by omega) (by omega)
    have e' : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by grind
    have e : s * x * (s * x) = s * s * (x * x) := by grind
    omega
  have s1 := fin _ (by omega : s * s * ((2 * (a * k) - b) * (2 * (a * k) - b)) ≤ b * b)
  have s2 := fin (b - 2 * (a * k)) (by
    have e : (b - 2 * (a * k)) * (b - 2 * (a * k)) = (2 * (a * k) - b) * (2 * (a * k) - b) := by grind
    rw [e]; omega)
  have s3 := fin _ (by omega : s * s * ((2 * (a * l) - b) * (2 * (a * l) - b)) ≤ b * b)
  have s4 := fin (b - 2 * (a * l)) (by
    have e : (b - 2 * (a * l)) * (b - 2 * (a * l)) = (2 * (a * l) - b) * (2 * (a * l) - b) := by grind
    rw [e]; omega)
  exact ⟨s1, s2, s3, s4, by omega⟩

/-- the range for sharp estimates; `s` can be any large number -/
structure Thin (s R : Int) (a b : Nat) {n : Nat} (J : Fin n → Nat) : Prop where
  t1 : 4000000 * (s * s) * a ≤ b
  t2 : a * R ≤ 6000 * b
  t3 : ∃ S : Int, 1 ≤ S ∧ R ≤ S * S ∧ 4000000 * (s * s) * (R * S) ≤ b
  t4 : ∃ H : Int, 1 ≤ H ∧ (∀ j, j < 3 → -H ≤ dev J b j ∧ dev J b j ≤ H) ∧ 4000000 * (s * s) * (a * H) ≤ b ∧ 10000000000 * (H * H) ≤ b

section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int} {p s : Fin m}
theorem Cor.sum (h : Cor R L a b D sb sa c μ τ β p s) : μ + τ + β = 3 * b - n := by
  have sY := rot3 (dev (gb sb) b) h.hc
  rw [dev_sum (gb_lt sb) b, h.u0, h.u1, h.u2] at sY
  omega
theorem Cor.corr_eq (h : Cor R L a b D sb sa c μ τ β p s) : (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) = 2 * (μ * μ + τ * τ + β * β - (3 * b - n)) := by
  have hc := h.hc
  have hm := h.drw.hm
  have e1 : sqd (ga sa) a = dev (ga sa) a c * dev (ga sa) a c + dev (ga sa) a (pl c 1) * dev (ga sa) a (pl c 1) + dev (ga sa) a (pl c 2) * dev (ga sa) a (pl c 2) := (rot3 (fun j => dev (ga sa) a j * dev (ga sa) a j) hc).symm
  have e2 : sqd (gb sb) b = dev (gb sb) b c * dev (gb sb) b c + dev (gb sb) b (pl c 1) * dev (gb sb) b (pl c 1) + dev (gb sb) b (pl c 2) * dev (gb sb) b (pl c 2) := (rot3 (fun j => dev (gb sb) b j * dev (gb sb) b j) hc).symm
  rw [e1, e2, h.t0, h.t1, h.t2, h.u0, h.u1, h.u2, Int.neg_mul_neg μ, Int.neg_mul_neg τ, Int.neg_mul_neg β]
  have : (-2 * -2 + 0 * 0 + 0 * 0 - (3 * (a : Int) - m)) = 2 := by omega
  rw [this]
/-- the numbers for the special edges at one corner -/
theorem spec_num {a b k τ β H : Int} (ha : 1 ≤ a) (hk : 0 ≤ k) (h1 : -H ≤ τ) (h2 : -H ≤ β ∧ β ≤ H) :
    a * (k * k) - k * k - k * b - 2 * (k * (a * H)) ≤ k * (V0 a b β + τ * (a - 1)) + (a - 1) * (k * k - k) := by
  have e : k * (V0 a b β + τ * (a - 1)) + (a - 1) * (k * k - k) = a * (k * k) - k * k - k * b + k * ((a - 1) * (τ - β)) + k * β := by unfold V0; grind
  have p1 := Int.mul_nonneg hk (Int.mul_nonneg (by omega : 0 ≤ a - 1) (by omega : 0 ≤ τ - β + 2 * H))
  have p2 := Int.mul_nonneg hk (by omega : 0 ≤ β + 2 * H)
  have e1 : k * ((a - 1) * (τ - β + 2 * H)) = k * ((a - 1) * (τ - β)) + 2 * (k * (a * H)) - 2 * (k * H) := by grind
  have e2 : k * (β + 2 * H) = k * β + 2 * (k * H) := by grind
  omega
/-- the correction term is small -/
theorem Cor.corr_H (h : Cor R L a b D sb sa c μ τ β p s) {H : Int} (H1 : 1 ≤ H) (H2 : ∀ j, j < 3 → -H ≤ dev (gb sb) b j ∧ dev (gb sb) b j ≤ H) (H4 : 10000000000 * (H * H) ≤ b) :
    (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) ≤ a * H := by
  have r5 := h.drw.reg.r5
  have d0 := H2 _ h.hc
  have d1 := H2 _ (pl_lt c 1)
  have d2 := H2 _ (pl_lt c 2)
  rw [h.u0] at d0
  rw [h.u1] at d1
  rw [h.u2] at d2
  rw [h.corr_eq]
  have sq : ∀ y : Int, -H ≤ y → y ≤ H → y * y ≤ H * H := fun y y1 y2 => by
    have := Int.mul_nonneg (by omega : 0 ≤ H - y) (by omega : 0 ≤ H + y)
    have e : (H - y) * (H + y) = H * H - y * y := by grind
    omega
  have s1 := sq μ (by omega) (by omega)
  have s2 := sq τ (by omega) (by omega)
  have s3 := sq β (by omega) (by omega)
  have hn := h.drw.hn
  have Ha : 100 * H ≤ a := by
    refine Int.not_lt.1 fun g => ?_
    have := Int.mul_le_mul (by omega : (a : Int) ≤ 100 * H) (by omega : (a : Int) ≤ 100 * H) (by omega) (by omega)
    have e : 100 * H * (100 * H) = 10000 * (H * H) := by grind
    have := Int.mul_pos (by omega : 0 < H) (by omega : 0 < H)
    omega
  have := Int.mul_le_mul_of_nonneg_right Ha (by omega : 0 ≤ H)
  have := mul_self_nonneg H
  rw [Int.mul_assoc] at *
  omega
/-- **The first estimate** for a drawing that is better than the formula -/
theorem Cor.first (h : Cor R L a b D sb sa c μ τ β p s) {x : Int} (hx : 1 ≤ x) (T : Thin x R a b (gb sb)) {k l : Int} (hk : k = ct (OS D sb sa p)) (hl : l = ct (OS (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s))
    (B : Btr a b (crossings D) (tri a (3 * a - m) * tri b (3 * b - n))) :
    x * (2 * (a * k) - b) ≤ b ∧ x * (b - 2 * (a * k)) ≤ b ∧ x * (2 * (a * l) - b) ≤ b ∧ x * (b - 2 * (a * l)) ≤ b ∧ x * x * (a * SP D sb sa a b c) ≤ b * b := by
  have hN := h.near
  have hc := h.hc
  have ix := mir_index hc
  obtain ⟨k0, l0, kl⟩ := h.kl
  rw [← hk] at k0 kl
  rw [← hl] at l0 kl
  have z := h.drw.reg.sizes
  have r5 := h.drw.reg.r5
  have r3 := h.drw.reg.r3
  have hR := h.drw.reg.hR
  obtain ⟨S, S1, S2, S3⟩ := T.t3
  obtain ⟨H, H1, H2, H3, H4⟩ := T.t4
  have d0 := H2 _ hc
  have d1 := H2 _ (pl_lt c 1)
  have d2 := H2 _ (pl_lt c 2)
  rw [h.u0] at d0
  rw [h.u1] at d1
  rw [h.u2] at d2
  have st := h.star hk hl
  have X0 := XT_nonneg (D := D) (sb := sb) (sa := sa) (a := a) (c := c) (p := p)
  have X0' := XT_nonneg (D := Stable.mir D) (sb := fun v => 6 - sb v) (sa := fun s => 6 - sa s) (a := a) (c := 2 - c) (p := s)
  -- the losses
  have q1 := h.loss_first k0 S1 (by omega) (by omega) fun j hj => (H2 j hj).1
  have q2 := h.mir.loss_first l0 S1 (by omega) (by omega : 0 ≤ H) fun j hj => by
    rw [mir_dev_b' hN hj]; exact (H2 _ (Nat.mod_lt _ (by decide))).1
  have e1 : SXA (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) b (2 - c) + SXA (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) b (pl (2 - c) 1) + SXA (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) b (pl (2 - c) 2) =
      SXA D sb sa b c + SXA D sb sa b (pl c 1) + SXA D sb sa b (pl c 2) := by
    rw [mir_SXA hN (by omega), mir_SXA hN (pl_lt _ _), mir_SXA hN (pl_lt _ _), ix.2.1, ix.2.2.2, show 2 - (2 - c) = c by omega]; omega
  rw [e1] at q2
  have sp : SXA D sb sa b c + SXA D sb sa b (pl c 1) + SXA D sb sa b (pl c 2) ≤ SP D sb sa a b c := by
    have n0 := SXB_nonneg (D := D) (sb := sb) (sa := sa) a (pl c 2)
    have y1 := SQR_nonneg (D := D) (sb := sb) (sa := sa) c
    have y2 := SQR_nonneg (D := D) (sb := sb) (sa := sa) (pl c 1)
    have y3 := SQR_nonneg (D := D) (sb := sb) (sa := sa) (pl c 2)
    have y4 := SQL_nonneg (D := D) (sb := sb) (sa := sa) c
    have y5 := SQL_nonneg (D := D) (sb := sb) (sa := sa) (pl c 1)
    have y6 := SQL_nonneg (D := D) (sb := sb) (sa := sa) (pl c 2)
    unfold SP; omega
  -- the special edges
  have f1 := spec_num (a := a) (b := b) (H := H) (by omega) k0 (by omega : -H ≤ τ) (by omega : -H ≤ β ∧ β ≤ H)
  have f2 := spec_num (a := a) (b := b) (H := H) (by omega) l0 (by omega : -H ≤ μ) (by omega : -H ≤ β ∧ β ≤ H)
  -- the best number of special edges
  have g0 := Nat.div_add_mod b (2 * a)
  have g1 := Nat.mod_lt b (by omega : 2 * a > 0)
  have g3 : 2 ≤ b / (2 * a) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  generalize b / (2 * a) = q at g0 g3
  have g2 : ((2 * a * q : Nat) : Int) = 2 * (a * q) := by push_cast; exact Int.mul_assoc _ _ _
  have B1 := B q (by omega)
  have e2 : ((b : Int) - a) * (q + q) - (a - 1) * (q * q - q + q * q - q) - q * q = 2 * (q * b) - 2 * (a * (q * q)) + (q * (q - 2)) := by grind
  have g4 := Int.mul_nonneg (by omega : (0 : Int) ≤ q) (by omega : (0 : Int) ≤ q - 2)
  have quad := quad_num (a := a) (b := b) (k := k) (l := l) (q := q) (by omega) (by omega) (by omega)
  -- the correction term
  have cr := h.corr_H H1 H2 H4
  -- the squares
  have m1 := Int.mul_le_mul kl kl (by omega) (by omega)
  have m2 := Int.mul_nonneg k0 l0
  have e3 : (k + l) * (k + l) = k * k + l * l + 2 * (k * l) := by grind
  rw [e3] at m1
  have m3 := Int.mul_le_mul_of_nonneg_right (by omega : k * k + l * l ≤ R * R) (by omega : 0 ≤ S)
  have m4 := Int.mul_le_mul_of_nonneg_right kl (Int.mul_nonneg (by omega : (0 : Int) ≤ a) (by omega : 0 ≤ H))
  rw [Int.add_mul] at m3 m4
  refine first_pass (S := S) (H := H) (X := 4 * (a * (k * k + l * l)) - 4 * ((k + l) * b) + 8 * (q * b) - 8 * (a * (q * q))) (cr := (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n))) (by omega) (by omega) hR S1 H1 hx rfl SP_nonneg T.t1 T.t2 S3 H3 cr quad.2 ?_
  have e4 : a * (k * k + l * l) = a * (k * k) + a * (l * l) := Int.mul_add _ _ _
  have e5 : (k + l) * (b : Int) = k * b + l * b := Int.add_mul _ _ _
  rw [e4, e5]
  omega
end
end BookCrossing.Stable
