import BookCrossing.Any.Lower
import BookCrossing.Full.Point
/-!
# Words, pairs and edges with exact integers

For all `m` and `n`; `a` and `b` are any numbers near a third of `m` and `n`, `d = 3 a - m` and `d' = 3 b - n`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- a product of two neighbouring integers is not negative -/
theorem mul_succ_nonneg (z : Int) : 0 ≤ z * (z + 1) := by
  rcases (by omega : 0 ≤ z ∨ z ≤ -1) with h | h
  · exact Int.mul_nonneg h (by omega)
  · have := Int.mul_nonneg (by omega : 0 ≤ -z) (by omega : 0 ≤ -(z + 1)); grind

/-! ## Words -/
theorem three_exact {a d u v w : Int} (h : u + v + w = 3 * a - d) : tri a d + (u - a) * (u - a + 1) ≤ u * u + v * v + w * w - (3 * a - d) := by
  have p1 := mul_succ_nonneg (v - a)
  have p2 := mul_succ_nonneg (w - a)
  have id : u * u + v * v + w * w - (3 * a - d) = tri a d + (u - a) * (u - a + 1) + (v - a) * (v - a + 1) + (w - a) * (w - a + 1) := by
    have g : u = 3 * a - d - v - w := by omega
    unfold tri; rw [g]; grind
  omega

/-- the number of pairs of indices with the same value -/
theorem word_sq {m : Nat} (N : Fin m → Nat) (hN : ∀ s, N s < 3) : (su fun s => su fun t => ne s t * bi (Nat.beq (N s) (N t))) = gs N 0 * gs N 0 + gs N 1 * gs N 1 + gs N 2 * gs N 2 - m := by
  unfold gs
  rw [← su_mul, ← su_mul, ← su_mul, ← su_add, ← su_add]
  have h2 : ∀ s, (su fun t => ne s t * bi (Nat.beq (N s) (N t))) = (su fun t => bi (Nat.beq (N s) 0) * bi (Nat.beq (N t) 0)) + (su fun t => bi (Nat.beq (N s) 1) * bi (Nat.beq (N t) 1)) +
      (su fun t => bi (Nat.beq (N s) 2) * bi (Nat.beq (N t) 2)) - 1 := by
    intro s
    have h3 := su_eq s fun t => bi (Nat.beq (N s) (N t))
    rw [bi_true (Nat.beq_refl _)] at h3
    rw [← su_add, ← su_add]
    rw [show (su fun t => ne s t * bi (Nat.beq (N s) (N t))) = (su fun t => bi (Nat.beq (N s) (N t))) - su fun t => bi (decide (s = t)) * bi (Nat.beq (N s) (N t)) by
      rw [← su_sub]; exact su_congr fun t => by unfold ne; rw [Int.sub_mul, Int.one_mul], h3]
    refine congrArg (· - 1) (su_congr fun t => ?_)
    have g1 := hN s
    have g2 := hN t
    rcases (by omega : N s = 0 ∨ N s = 1 ∨ N s = 2) with e | e | e <;> rcases (by omega : N t = 0 ∨ N t = 1 ∨ N t = 2) with e' | e' | e' <;> rw [e, e'] <;> rfl
  rw [su_congr h2, su_sub, su_const, Int.one_mul]
theorem word_exact {m : Nat} (a : Nat) (N : Fin m → Nat) (hN : ∀ s, N s < 3) {x : Nat} (hx : x < 3) :
    2 * tri a (3 * a - m) + 2 * ((gs N x - a) * (gs N x - a + 1)) ≤ 2 * su fun s => su fun t => ne s t * bi (Nat.beq (N s) (N t)) := by
  rw [word_sq N hN]
  have h4 := size_sum hN
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl
  · have := three_exact (a := a) (d := 3 * a - m) (u := gs N 0) (v := gs N 1) (w := gs N 2) (by omega); omega
  · have := three_exact (a := a) (d := 3 * a - m) (u := gs N 1) (v := gs N 0) (w := gs N 2) (by omega); omega
  · have := three_exact (a := a) (d := 3 * a - m) (u := gs N 2) (v := gs N 0) (w := gs N 1) (by omega); omega

/-! ## Pairs -/
theorem pair_exact (e x y E F : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hE : 0 ≤ E) (hF : 0 ≤ F) :
    2 * (pos e * (pos e + 1)) - 2 * (E * (E - 1)) - 2 * (F * (F - 1)) - 4 * (E * pos (-e)) - 4 * (F * pos (-e)) ≤ 2 * ((e + x + y) * (e + x + y + 1)) - 4 * (E * y) - 4 * (F * x) := by
  -- it is enough to look at the larger one of `E` and `F`
  have key : ∀ M : Int, 0 ≤ M → 2 * (pos e * (pos e + 1)) - 2 * (M * (M - 1)) - 4 * (M * pos (-e)) ≤ 2 * ((e + x + y) * (e + x + y + 1)) - 4 * (M * (x + y)) := by
    intro M hM
    rcases Int.le_total 0 e with h | h
    · rw [pos_of_nonneg h, pos_of_neg (by omega : -e ≤ 0)]
      rcases (by omega : e + 1 ≤ 2 * M ∨ 2 * M ≤ e) with g | g
      · have p1 := mul_succ_nonneg (e + x + y - M)
        have p2 := Int.mul_nonneg h (by omega : 0 ≤ 2 * M - (e + 1))
        grind
      · -- the left factor grows
        have p1 := Int.mul_nonneg (by omega : 0 ≤ x + y) (by omega : 0 ≤ 2 * e - 2 * M + (x + y) + 1)
        have p2 := mul_succ_nonneg (M - 1)
        grind
    · rw [pos_of_neg h, pos_of_nonneg (by omega : 0 ≤ -e)]
      have p1 := mul_succ_nonneg (e + x + y - M)
      grind
  have a1 := mul_succ_nonneg (E - 1)
  have a2 := mul_succ_nonneg (F - 1)
  have a3 := Int.mul_nonneg hE (pos_nonneg (-e))
  have a4 := Int.mul_nonneg hF (pos_nonneg (-e))
  rcases Int.le_total F E with g | g
  · have k := key E hE
    have p := Int.mul_nonneg (by omega : 0 ≤ E - F) hx
    grind
  · have k := key F hF
    have p := Int.mul_nonneg (by omega : 0 ≤ F - E) hy
    grind

section
variable {n : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool}
theorem pair_sum_exact (e x y E F : Fin n → Int) (he : ∀ v w, R v w = true → e v = e w) (hx : ∀ v, 0 ≤ x v) (hy : ∀ v, 0 ≤ y v) (hE : ∀ v, 0 ≤ E v) (hF : ∀ v, 0 ≤ F v) :
    (su fun v => su fun w => bi (R v w) * (2 * (pos (e v) * (pos (e v) + 1)))) - (su fun v => rg R v * (2 * (E v * (E v - 1)) + 4 * (E v * pos (-e v)))) - (su fun w => lf R w * (2 * (F w * (F w - 1)) + 4 * (F w * pos (-e w)))) ≤
      (su fun v => su fun w => bi (R v w) * (2 * ((e v + x v + y w) * (e v + x v + y w + 1)))) - 4 * (su fun v => E v * su fun w => bi (R v w) * y w) - 4 * su fun w => F w * su fun v => bi (R v w) * x v := by
  have e1 : (su fun v => rg R v * (2 * (E v * (E v - 1)) + 4 * (E v * pos (-e v)))) = su fun v => su fun w => bi (R v w) * (2 * (E v * (E v - 1)) + 4 * (E v * pos (-e v))) := su_congr fun v => (su_smul' _ _).symm
  have e2 : (su fun w => lf R w * (2 * (F w * (F w - 1)) + 4 * (F w * pos (-e w)))) = su fun v => su fun w => bi (R v w) * (2 * (F w * (F w - 1)) + 4 * (F w * pos (-e w))) := by
    rw [su_comm fun v w => bi (R v w) * (2 * (F w * (F w - 1)) + 4 * (F w * pos (-e w)))]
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
  have h : bi (R v w) * (2 * (pos (e v) * (pos (e v) + 1)) - 2 * (E v * (E v - 1)) - 2 * (F w * (F w - 1)) - 4 * (E v * pos (-e v)) - 4 * (F w * pos (-e w))) ≤
      bi (R v w) * (2 * ((e v + x v + y w) * (e v + x v + y w + 1)) - 4 * (E v * y w) - 4 * (F w * x v)) := bi_mul_le fun r => by
    have := pair_exact (e v) (x v) (y w) (E v) (F w) (hx v) (hy w) (hE v) (hF w)
    rwa [← he v w r]
  grind
end

/-! ## Edges between opposite groups -/
section
variable {n m : Nat} {J : Fin n → Nat} {I : Fin m → Nat} {Rb : Fin n → Fin n → Bool} {Ra : Fin m → Fin m → Bool} (O : Fin n → Fin m → Bool)
/-- the value of the edge `q p` -/
def edgeVal (Rb : Fin n → Fin n → Bool) (Ra : Fin m → Fin m → Bool) (H : Fin n → Fin m → Int) (u : Fin n → Int) (v : Fin m → Int) (q : Fin n) (p : Fin m) : Int :=
  4 * H q p - 4 * (rg Rb q * lf Ra p) - 4 * (rg Ra p * lf Rb q) - 4 * (rg Rb q * u q) - 4 * (rg Ra p * v p)
theorem type_exact (hb : Ord J Rb) (ha : Ord I Ra) (cb ca : Nat → Nat) (hO : ∀ q p, O q p = true → I p = ca (J q)) (hO' : ∀ q p, O q p = true → J q = cb (I p))
    (H : Fin n → Fin m → Int) (u : Fin n → Int) (v : Fin m → Int) :
    (su fun q => su fun p => bi (O q p) * edgeVal Rb Ra H u v q p) ≤ 4 * (su fun q => su fun p => bi (O q p) * H q p)
      - (su fun q => rg Rb q * (2 * (eb O q * (eb O q - 1)) + 4 * (eb O q * u q))) - su fun p => rg Ra p * (2 * (ea O p * (ea O p - 1)) + 4 * (ea O p * v p)) := by
  have h1 : (su fun q => rg Rb q * (2 * (eb O q * (eb O q - 1)) + 4 * (eb O q * u q))) ≤ su fun q => su fun p => bi (O q p) * (4 * (rg Rb q * lf Ra p) + 4 * (rg Rb q * u q)) := by
    refine su_le fun q => ?_
    have g1 := ha.rank (O q) (ca (J q)) fun p e => hO q p e
    have g0 : (su fun p => bi (O q p) * (2 * lf Ra p + 1)) = 2 * (su fun p => bi (O q p) * lf Ra p) + eb O q := by
      unfold eb
      rw [← su_smul, ← su_add]
      exact su_congr fun p => by grind
    rw [g0] at g1
    have g1 : eb O q * (eb O q - 1) ≤ 2 * su fun p => bi (O q p) * lf Ra p := by
      have : eb O q * eb O q ≤ 2 * (su fun p => bi (O q p) * lf Ra p) + eb O q := g1
      rw [Int.mul_sub, Int.mul_one]; omega
    have g2 := Int.mul_le_mul_of_nonneg_left g1 (rg_nonneg (R := Rb) q)
    have g3 : (su fun p => bi (O q p) * (4 * (rg Rb q * lf Ra p) + 4 * (rg Rb q * u q))) = 4 * (rg Rb q * su fun p => bi (O q p) * lf Ra p) + 4 * (rg Rb q * u q) * eb O q := by
      unfold eb
      rw [← su_smul, ← su_smul, ← su_smul, ← su_add]
      exact su_congr fun p => by grind
    rw [g3]
    grind
  have h2 : (su fun p => rg Ra p * (2 * (ea O p * (ea O p - 1)) + 4 * (ea O p * v p))) ≤ su fun q => su fun p => bi (O q p) * (4 * (rg Ra p * lf Rb q) + 4 * (rg Ra p * v p)) := by
    rw [su_comm fun q p => bi (O q p) * (4 * (rg Ra p * lf Rb q) + 4 * (rg Ra p * v p))]
    refine su_le fun p => ?_
    have g1 := hb.rank (fun q => O q p) (cb (I p)) fun q e => hO' q p e
    have g0 : (su fun q => bi (O q p) * (2 * lf Rb q + 1)) = 2 * (su fun q => bi (O q p) * lf Rb q) + ea O p := by
      unfold ea
      rw [← su_smul, ← su_add]
      exact su_congr fun q => by grind
    rw [g0] at g1
    have g1 : ea O p * (ea O p - 1) ≤ 2 * su fun q => bi (O q p) * lf Rb q := by
      have : ea O p * ea O p ≤ 2 * (su fun q => bi (O q p) * lf Rb q) + ea O p := g1
      rw [Int.mul_sub, Int.mul_one]; omega
    have g2 := Int.mul_le_mul_of_nonneg_left g1 (rg_nonneg (R := Ra) p)
    have g3 : (su fun q => bi (O q p) * (4 * (rg Ra p * lf Rb q) + 4 * (rg Ra p * v p))) = 4 * (rg Ra p * su fun q => bi (O q p) * lf Rb q) + 4 * (rg Ra p * v p) * ea O p := by
      unfold ea
      rw [← su_smul, ← su_smul, ← su_smul, ← su_add]
      exact su_congr fun q => by grind
    rw [g3]
    grind
  have h3 : (su fun q => su fun p => bi (O q p) * edgeVal Rb Ra H u v q p) = su fun q => su fun p => 4 * (bi (O q p) * H q p) - bi (O q p) * (4 * (rg Rb q * lf Ra p) + 4 * (rg Rb q * u q)) - bi (O q p) * (4 * (rg Ra p * lf Rb q) + 4 * (rg Ra p * v p)) := by
    refine su_congr fun q => su_congr fun p => ?_
    unfold edgeVal; grind
  rw [h3, su_congr fun q => (su_sub _ _).trans (congrArg (· - _) ((su_sub _ _).trans (congrArg (· - _) (su_smul _ _)))), su_sub, su_sub, su_smul]
  omega
end
end BookCrossing.Stable
