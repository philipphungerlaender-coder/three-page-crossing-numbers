import BookCrossing.Quad.Sum
/-!
# Vertices ordered within their groups

`J v` is the group of the vertex `v`, and `R v w` means that `v` and `w` are in the same group and `v` comes first. The number of vertices before `v` is `lf R v`, the number behind `v` is `rg R v`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

structure Ord {n : Nat} (J : Fin n → Nat) (R : Fin n → Fin n → Bool) : Prop where
  grp : ∀ v w, R v w = true → J v = J w
  tot : ∀ v w, J v = J w → v = w ∨ R v w = true ∨ R w v = true
  asy : ∀ v w, R v w = true → R w v = false
  tra : ∀ u v w, R u v = true → R v w = true → R u w = true

section
variable {n : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool}
theorem Ord.irr (h : Ord J R) (v : Fin n) : R v v = false := by
  cases e : R v v
  · rfl
  · have := h.asy v v e; rw [e] at this; exact this
/-- the other direction -/
theorem Ord.rev (h : Ord J R) : Ord J fun v w => R w v where
  grp v w e := (h.grp w v e).symm
  tot v w e := by
    rcases h.tot v w e with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h1)
  asy v w e := h.asy w v e
  tra u v w e1 e2 := h.tra w v u e2 e1
def lf (R : Fin n → Fin n → Bool) (q : Fin n) : Int := su fun w => bi (R w q)
def rg (R : Fin n → Fin n → Bool) (q : Fin n) : Int := su fun w => bi (R q w)
/-- the number of vertices of a group -/
def gs (J : Fin n → Nat) (j : Nat) : Int := su fun w => bi (Nat.beq (J w) j)
theorem lf_nonneg (q : Fin n) : 0 ≤ lf R q := su_nonneg fun _ => bi_nonneg _
theorem rg_nonneg (q : Fin n) : 0 ≤ rg R q := su_nonneg fun _ => bi_nonneg _
theorem Ord.three (h : Ord J R) (q w : Fin n) : bi (R w q) + bi (R q w) + bi (decide (q = w)) = bi (Nat.beq (J w) (J q)) := by
  by_cases e : q = w
  · rw [← e, h.irr, bi_true (decide_eq_true rfl), bi_true (Nat.beq_refl _), bi_false rfl]; rfl
  · rw [bi_false (decide_eq_false e)]
    by_cases f : J w = J q
    · rw [f, bi_true (Nat.beq_refl _)]
      rcases h.tot w q f with g | g | g
      · exact absurd g.symm e
      · rw [h.asy _ _ g, g]; rfl
      · rw [h.asy _ _ g, g]; rfl
    · have h1 : R w q = false := by
        cases g : R w q
        · rfl
        · exact absurd (h.grp _ _ g) f
      have h2 : R q w = false := by
        cases g : R q w
        · rfl
        · exact absurd (h.grp _ _ g).symm f
      rw [h1, h2, bi_false (p := Nat.beq (J w) (J q)) (by
        cases g : Nat.beq (J w) (J q)
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true g) f)]; rfl
theorem Ord.size (h : Ord J R) (q : Fin n) : lf R q + rg R q + 1 = gs J (J q) := by
  unfold lf rg gs
  rw [← su_congr (h.three q), su_add, su_add, su_eq1]

/-! ## Sums over the groups -/
theorem three_groups {j : Nat} (h : j < 3) : bi (Nat.beq j 0) + bi (Nat.beq j 1) + bi (Nat.beq j 2) = 1 := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> rfl
/-- the sum over the groups -/
theorem sum_groups {n : Nat} {J : Fin n → Nat} (hJ : ∀ w, J w < 3) (G : Nat → Int) : (su fun v => G (J v)) = gs J 0 * G 0 + gs J 1 * G 1 + gs J 2 * G 2 := by
  unfold gs
  rw [← su_smul', ← su_smul', ← su_smul', ← su_add, ← su_add]
  refine su_congr fun v => ?_
  rcases (by have := hJ v; omega : J v = 0 ∨ J v = 1 ∨ J v = 2) with e | e | e <;> rw [e]
  · show G 0 = 1 * G 0 + 0 * G 1 + 0 * G 2; omega
  · show G 1 = 0 * G 0 + 1 * G 1 + 0 * G 2; omega
  · show G 2 = 0 * G 0 + 0 * G 1 + 1 * G 2; omega
theorem size_sum {n : Nat} {J : Fin n → Nat} (hJ : ∀ w, J w < 3) : gs J 0 + gs J 1 + gs J 2 = n := by
  have := sum_groups hJ fun _ => 1
  rw [su_const] at this; omega
/-- sums over the pairs of all groups -/
theorem Ord.pairs {n : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool} (h : Ord J R) (hJ : ∀ w, J w < 3) (F : Nat → Int) :
    2 * (su fun v => su fun w => bi (R v w) * F (J v)) = gs J 0 * ((gs J 0 - 1) * F 0) + gs J 1 * ((gs J 1 - 1) * F 1) + gs J 2 * ((gs J 2 - 1) * F 2) := by
  rw [← sum_groups hJ fun j => (gs J j - 1) * F j]
  have e1 : (su fun v => su fun w => bi (R v w) * F (J v)) = su fun v => rg R v * F (J v) := su_congr fun v => su_smul' _ _
  have e2 : (su fun v => su fun w => bi (R v w) * F (J v)) = su fun v => lf R v * F (J v) := by
    rw [su_congr fun v => su_congr fun w => bi_mul_congr (y := F (J w)) fun r => by rw [h.grp v w r], su_comm fun v w => bi (R v w) * F (J w)]
    exact su_congr fun v => su_smul' _ _
  have e3 : (su fun v => lf R v * F (J v)) + (su fun v => rg R v * F (J v)) = su fun v => (gs J (J v) - 1) * F (J v) := by
    rw [← su_add]
    exact su_congr fun v => by rw [← Int.add_mul]; have := h.size v; congr 1; omega
  omega

/-! ## The vertices of a part of a group have different ranks -/
/-- squares of sums over a part of one group -/
theorem Ord.square (h : Ord J R) (O : Fin n → Bool) (X : Fin n → Int) (c : Nat) (hO : ∀ w, O w = true → J w = c) :
    (su fun w => bi (O w) * X w) * (su fun w => bi (O w) * X w) =
      (su fun w => bi (O w) * (X w * X w)) + 2 * su fun w => bi (O w) * (X w * su fun x => bi (R x w) * (bi (O x) * X x)) := by
  rw [← su_mul]
  have key : ∀ w x, bi (O w) * X w * (bi (O x) * X x) = bi (decide (w = x)) * (bi (O w) * X w * (bi (O x) * X x)) +
      bi (O w) * X w * (bi (R x w) * (bi (O x) * X x)) + bi (O x) * X x * (bi (R w x) * (bi (O w) * X w)) := by
    intro w x
    cases e : O w
    · rw [bi_false rfl]; grind
    · cases f : O x
      · rw [bi_false rfl]; grind
      · have g := h.three w x
        rw [bi_true (p := Nat.beq (J x) (J w)) (by rw [hO _ e, hO _ f]; exact Nat.beq_refl _)] at g
        rw [bi_true rfl]; grind
  rw [su_congr fun w => (su_congr (key w)).trans ((su_add _ _).trans (congrArg (· + _) (su_add _ _))), su_add, su_add]
  have e1 : (su fun w => su fun x => bi (decide (w = x)) * (bi (O w) * X w * (bi (O x) * X x))) = su fun w => bi (O w) * (X w * X w) := by
    refine su_congr fun w => ?_
    rw [su_eq w fun x => bi (O w) * X w * (bi (O x) * X x)]
    have := bi_sq (O w); grind
  have e2 : (su fun w => su fun x => bi (O w) * X w * (bi (R x w) * (bi (O x) * X x))) = su fun w => bi (O w) * (X w * su fun x => bi (R x w) * (bi (O x) * X x)) :=
    su_congr fun w => by rw [su_smul, Int.mul_assoc]
  have e3 : (su fun w => su fun x => bi (O x) * X x * (bi (R w x) * (bi (O w) * X w))) = su fun w => bi (O w) * (X w * su fun x => bi (R x w) * (bi (O x) * X x)) := by
    rw [su_comm fun w x => bi (O x) * X x * (bi (R w x) * (bi (O w) * X w))]; exact e2
  rw [e1, e2, e3]; omega
/-- The vertices of a part of a group have different ranks. -/
theorem Ord.rank (h : Ord J R) (O : Fin n → Bool) (c : Nat) (hO : ∀ w, O w = true → J w = c) :
    (su fun w => bi (O w)) * (su fun w => bi (O w)) ≤ su fun w => bi (O w) * (2 * lf R w + 1) := by
  have h1 := h.square O (fun _ => 1) c hO
  simp only [Int.mul_one, Int.one_mul] at h1
  rw [h1, ← su_smul, ← su_add]
  refine su_le fun w => ?_
  have h2 : (su fun x => bi (R x w) * bi (O x)) ≤ lf R w := su_le fun x => by
    have h3 := (bi_01 (O x)).2
    have h4 := Int.mul_le_mul_of_nonneg_left h3 (bi_nonneg (R x w))
    omega
  have h5 := Int.mul_le_mul_of_nonneg_left h2 (bi_nonneg (O w))
  grind
/-- few vertices of a group have a small rank -/
theorem Ord.few (h : Ord J R) (S : Fin n → Bool) (c : Nat) (hS : ∀ v, S v = true → J v = c) {k K : Int} (hk : 0 ≤ k) (hK : 0 ≤ K) (hv : ∀ v, S v = true → k * (2 * lf R v + 1) ≤ K) :
    k * (su fun v => bi (S v)) ≤ K := by
  have h1 := Int.mul_le_mul_of_nonneg_left (h.rank S c hS) hk
  have h2 : k * (su fun v => bi (S v) * (2 * lf R v + 1)) ≤ (su fun v => bi (S v)) * K := by
    rw [← su_smul, ← su_smul']
    exact su_le fun v => by rw [Int.mul_left_comm]; exact bi_mul_le (hv v)
  have h0 : 0 ≤ su fun v => bi (S v) := su_nonneg fun _ => bi_nonneg _
  generalize (su fun v => bi (S v)) = s at *
  rcases (by omega : k * s ≤ K ∨ K + 1 ≤ k * s) with g | g
  · exact g
  · exfalso
    have k2 := Int.mul_le_mul_of_nonneg_left g h0
    rcases (by omega : s = 0 ∨ 1 ≤ s) with r | r
    · rw [r, Int.mul_zero] at g; omega
    · grind
/-- few vertices of all groups have at most `C` vertices before them -/
theorem few_before (o : Ord J R) (hJ : ∀ w, J w < 3) {C : Int} (hC : 0 ≤ C) : (su fun q => bi (decide (lf R q ≤ C))) ≤ 3 * (2 * C + 1) := by
  have one : ∀ c, (su fun q => bi (decide (lf R q ≤ C) && Nat.beq (J q) c)) ≤ 2 * C + 1 := fun c => by
    have := o.few (fun q => decide (lf R q ≤ C) && Nat.beq (J q) c) c (fun q r => Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.1 r).2) (k := 1) (K := 2 * C + 1) (by decide) (by omega) fun q r => by
      have := of_decide_eq_true (Bool.and_eq_true_iff.1 r).1
      omega
    omega
  have h0 := one 0
  have h1 := one 1
  have h2 := one 2
  have e : (su fun q => bi (decide (lf R q ≤ C))) = (su fun q => bi (decide (lf R q ≤ C) && Nat.beq (J q) 0)) + (su fun q => bi (decide (lf R q ≤ C) && Nat.beq (J q) 1)) + su fun q => bi (decide (lf R q ≤ C) && Nat.beq (J q) 2) := by
    rw [← su_add, ← su_add]
    refine su_congr fun q => ?_
    have := three_groups (hJ q)
    rw [bi_and, bi_and, bi_and, ← Int.mul_add, ← Int.mul_add, this, Int.mul_one]
  omega

theorem sq3 (x y z : Int) : (x + y + z) * (x + y + z) ≤ 3 * (x * x + y * y + z * z) := by
  have h1 := mul_self_nonneg (x - y)
  have h2 := mul_self_nonneg (x - z)
  have h3 := mul_self_nonneg (y - z)
  grind
/-- If all `X w` are small, then the square of the sum is small against the sum weighted with the ranks. -/
theorem Ord.weight (h : Ord J R) (hJ : ∀ w, J w < 3) (X : Fin n → Int) (hX : ∀ w, 0 ≤ X w) {L A : Int} (hL : 0 ≤ L) (hA : ∀ w, L * X w ≤ A) :
    L * (su X * su X) ≤ 6 * su fun w => X w * (A * (lf R w + 1)) := by
  have one : ∀ j, L * ((su fun w => bi (Nat.beq (J w) j) * X w) * (su fun w => bi (Nat.beq (J w) j) * X w)) ≤ 2 * su fun w => bi (Nat.beq (J w) j) * (X w * (A * (lf R w + 1))) := by
    intro j
    rw [h.square (fun w => Nat.beq (J w) j) X j fun w e => Nat.eq_of_beq_eq_true e, Int.mul_add, ← su_smul, Int.mul_left_comm, ← su_smul, ← su_smul, ← su_smul, ← su_add]
    refine su_le fun w => ?_
    have h1 : (su fun x => bi (R x w) * (L * (bi (Nat.beq (J x) j) * X x))) ≤ su fun x => bi (R x w) * A := su_le fun x => bi_mul_le fun _ => by
      have h2 := Int.mul_le_mul_of_nonneg_right (bi_01 (Nat.beq (J x) j)).2 (hX x)
      have h3 := Int.mul_le_mul_of_nonneg_left h2 hL
      have h4 := hA x
      rw [Int.one_mul] at h3
      omega
    rw [su_smul', su_congr fun x => Int.mul_left_comm (bi (R x w)) L (bi (Nat.beq (J x) j) * X x), su_smul] at h1
    have h5 : X w * (L * X w) ≤ X w * A := Int.mul_le_mul_of_nonneg_left (hA w) (hX w)
    have h6 := Int.mul_le_mul_of_nonneg_left h1 (hX w)
    have h7 : 0 ≤ X w * A := by
      have := Int.mul_nonneg (hX w) (Int.mul_nonneg hL (hX w)); omega
    have h8 : L * (X w * X w) + 2 * (X w * (L * su fun x => bi (R x w) * (bi (Nat.beq (J x) j) * X x))) ≤ 2 * (X w * (A * (lf R w + 1))) := by
      show _ ≤ 2 * (X w * (A * ((su fun x => bi (R x w)) + 1)))
      grind
    have h9 := Int.mul_le_mul_of_nonneg_left h8 (bi_nonneg (Nat.beq (J w) j))
    grind
  have split : ∀ Y : Fin n → Int, su Y = (su fun w => bi (Nat.beq (J w) 0) * Y w) + (su fun w => bi (Nat.beq (J w) 1) * Y w) + su fun w => bi (Nat.beq (J w) 2) * Y w := by
    intro Y
    rw [← su_add, ← su_add]
    refine su_congr fun w => ?_
    have := three_groups (hJ w)
    rw [← Int.add_mul, ← Int.add_mul, this, Int.one_mul]
  have h0 := one 0
  have h1 := one 1
  have h2 := one 2
  rw [split X, split fun w => X w * (A * (lf R w + 1))]
  have h3 := Int.mul_le_mul_of_nonneg_left (sq3 (su fun w => bi (Nat.beq (J w) 0) * X w) (su fun w => bi (Nat.beq (J w) 1) * X w) (su fun w => bi (Nat.beq (J w) 2) * X w)) hL
  grind
/-- few wrong edges at the vertices before `q` -/
theorem Ord.before (h : Ord J R) (X : Fin n → Int) (hX : ∀ w, 0 ≤ X w) {L A B : Int} (hL : 8 ≤ L) (hA : 0 ≤ A) (hB : 4 ≤ B)
    (h1 : ∀ w, B ≤ 8 * rg R w → L * X w ≤ A) (h2 : L * su X ≤ A * B) (q : Fin n) (h3 : L * B ≤ L * gs J (J q) + B) :
    L * (su fun w => bi (R w q) * X w) ≤ 2 * A * lf R q := by
  by_cases e : B ≤ 8 * rg R q
  · have h4 : ∀ w, bi (R w q) * (L * X w) ≤ bi (R w q) * A := fun w => bi_mul_le fun r => h1 w (by
      have h5 : rg R q ≤ rg R w := su_le fun x => bi_le fun r2 => h.tra _ _ _ r r2
      omega)
    have h6 := su_le h4
    rw [su_smul', su_congr fun w => Int.mul_left_comm (bi (R w q)) L (X w), su_smul] at h6
    have h7 := Int.mul_nonneg hA (lf_nonneg (R := R) q)
    show _ ≤ 2 * A * su fun w => bi (R w q)
    have h8 : 0 ≤ A * su fun w => bi (R w q) := h7
    grind
  · have h4 := h.size q
    have h5 : B ≤ 2 * lf R q := by
      have h6 : L * (B - gs J (J q)) ≤ B := by rw [Int.mul_sub]; omega
      by_cases f : B - gs J (J q) ≤ 0
      · omega
      · have h7 := Int.mul_le_mul_of_nonneg_right hL (by omega : 0 ≤ B - gs J (J q)); omega
    have h6 : (su fun w => bi (R w q) * X w) ≤ su X := su_le fun w => by
      have h7 := Int.mul_le_mul_of_nonneg_right (bi_01 (R w q)).2 (hX w); omega
    have h7 := Int.mul_le_mul_of_nonneg_left h6 (by omega : 0 ≤ L)
    have h8 := Int.mul_le_mul_of_nonneg_left h5 hA
    grind
/-- If few vertices of the group are on one side of `q`, then enough of them are on the other side. -/
theorem half {n : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool} (h : Ord J R) (q : Fin n) {B : Int} (hB : 100 ≤ B) (h1 : 999 * B ≤ 1000 * gs J (J q)) (h2 : 1000 * rg R q ≤ B) : B ≤ 8 * lf R q := by
  have := h.size q; omega
end
end BookCrossing.Stable
