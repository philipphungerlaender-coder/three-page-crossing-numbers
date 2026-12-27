import BookCrossing.Square.Typical
import BookCrossing.Lower.Extra
/-!
# The cells of two vertices

Let `z` be a part of the group `B`, and let `s` be before `t` in the group `A`. The edges with `f = 2` between `z` and `A` are called cells. `two_rows` is a lower bound for what the cells of `s` and `t` cost together,
and `rows_cost` adds these costs for all pairs of vertices of a part of `A`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {n m : Nat} {J : Fin n → Nat} {I : Fin m → Nat} {Rb : Fin n → Fin n → Bool} {Ra : Fin m → Fin m → Bool}
/-- the number of vertices `v` in `z` with `f v t = c` -/
def rowc (z : Fin n → Bool) (f : Fin n → Fin m → Nat) (c : Nat) (t : Fin m) : Int := su fun v => bi (z v && Nat.beq (f v t) c)
theorem rowc_nonneg (z : Fin n → Bool) (f : Fin n → Fin m → Nat) (c : Nat) (t : Fin m) : 0 ≤ rowc z f c t := su_nonneg fun _ => bi_nonneg _
/-- what two wrong edges at one vertex cost -/
def twoc (x y : Nat) : Int := bi (!Nat.beq x 0) * bi (!Nat.beq y 0) + bi (Nat.beq x 2) * bi (Nat.beq y 2)
theorem twoc_nonneg (x y : Nat) : 0 ≤ twoc x y := Int.add_nonneg (Int.mul_nonneg (bi_nonneg _) (bi_nonneg _)) (Int.mul_nonneg (bi_nonneg _) (bi_nonneg _))
/-- what the edges between `z` and the two vertices `s`, `t` cost -/
def ZZ (Rb : Fin n → Fin n → Bool) (z : Fin n → Bool) (f : Fin n → Fin m → Nat) (s t : Fin m) : Int :=
  su fun v => su fun w => bi (Rb v w && (z v && z w)) * (skw (f v s) (f v t) (f w t) + twoc (f v s) (f v t))
theorem ZZ_nonneg (z : Fin n → Bool) (f : Fin n → Fin m → Nat) (s t : Fin m) : 0 ≤ ZZ Rb z f s t :=
  su_nonneg fun _ => su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (Int.add_nonneg (skw_nonneg _ _ _) (twoc_nonneg _ _))
/-- **The cells of two vertices** `s` before `t` -/
theorem two_rows (hb : Ord J Rb) {z : Fin n → Bool} {j : Nat} (hz : ∀ v, z v = true → J v = j) {f : Fin n → Fin m → Nat} (hf : ∀ v s, f v s < 3) (s t : Fin m) :
    2 * (rowc z f 2 s * rowc z f 2 t) ≤ ZZ Rb z f s t + rowc z f 2 t * rowc z f 2 t + rowc z f 2 t + rowc z f 2 t * rowc z f 1 t := by
  have out : ∀ (c : Nat) (t : Fin m) (v : Fin n), J v ≠ j → bi (z v && Nat.beq (f v t) c) = 0 := fun c t v h => by
    rw [show z v = false from Bool.eq_false_iff.2 fun e => h (hz v e)]; rfl
  have g1 := hb.prod (fun v => bi (z v && Nat.beq (f v s) 2)) (fun v => bi (z v && Nat.beq (f v t) 2)) j (out 2 s) (out 2 t)
  have g2 := hb.prod (fun v => bi (z v && Nat.beq (f v t) 2)) (fun v => bi (z v && Nat.beq (f v t) 2)) j (out 2 t) (out 2 t)
  have g3 := hb.prod (fun v => bi (z v && Nat.beq (f v t) 2)) (fun v => bi (z v && Nat.beq (f v t) 1)) j (out 2 t) (out 1 t)
  have e2 : (su fun v => bi (z v && Nat.beq (f v t) 2) * bi (z v && Nat.beq (f v t) 2)) = rowc z f 2 t := su_congr fun v => bi_sq _
  have e1 : (su fun v => bi (z v && Nat.beq (f v s) 2) * bi (z v && Nat.beq (f v t) 2)) ≤ rowc z f 2 t := su_le fun v => by
    have := Int.mul_le_mul_of_nonneg_right (bi_01 (z v && Nat.beq (f v s) 2)).2 (bi_nonneg (z v && Nat.beq (f v t) 2)); omega
  have e3 : 0 ≤ (su fun v => bi (z v && Nat.beq (f v t) 2) * bi (z v && Nat.beq (f v t) 1)) := su_nonneg fun v => Int.mul_nonneg (bi_nonneg _) (bi_nonneg _)
  rw [e2] at g2
  have key : 2 * (su fun v => su fun w => bi (Rb v w) * (bi (z v && Nat.beq (f v s) 2) * bi (z w && Nat.beq (f w t) 2) + bi (z v && Nat.beq (f v t) 2) * bi (z w && Nat.beq (f w s) 2))) ≤
      ZZ Rb z f s t + (su fun v => su fun w => bi (Rb v w) * (bi (z v && Nat.beq (f v t) 2) * bi (z w && Nat.beq (f w t) 2) + bi (z v && Nat.beq (f v t) 2) * bi (z w && Nat.beq (f w t) 2)))
        + su fun v => su fun w => bi (Rb v w) * (bi (z v && Nat.beq (f v t) 2) * bi (z w && Nat.beq (f w t) 1) + bi (z v && Nat.beq (f v t) 1) * bi (z w && Nat.beq (f w t) 2)) := by
    unfold ZZ
    rw [← su_smul, ← su_add, ← su_add]
    refine su_le fun v => ?_
    rw [← su_smul, ← su_add, ← su_add]
    refine su_le fun w => ?_
    cases Rb v w
    · simp only [Bool.false_and, bi_false (p := false) rfl, Int.zero_mul]; omega
    · cases z v
      · simp only [Bool.false_and, Bool.and_false, bi_false (p := false) rfl, Int.zero_mul]; omega
      · cases z w
        · simp only [Bool.false_and, Bool.and_false, bi_false (p := false) rfl, Int.zero_mul, Int.mul_zero]; omega
        · have k := skw_local ⟨f v s, hf v s⟩ ⟨f v t, hf v t⟩ ⟨f w t, hf w t⟩
          have u := Int.mul_le_mul_of_nonneg_left (bi_01 (Nat.beq (f w s) 2)).2 (bi_nonneg (Nat.beq (f v t) 2))
          unfold twoc
          simp only [Bool.true_and, bi_true (p := true) rfl, Int.one_mul]
          dsimp only at k
          grind
  unfold rowc at *
  rw [g1, g2, g3]
  omega

/-- the square of a sum over a part of a group -/
theorem rows_sq (ha : Ord I Ra) {kp : Fin m → Bool} {i : Nat} (hk : ∀ t, kp t = true → I t = i) (ν : Fin m → Int) :
    (su fun t => bi (kp t) * ν t) * (su fun t => bi (kp t) * ν t) = (su fun t => bi (kp t) * (ν t * ν t)) + 2 * su fun s => su fun t => bi (Ra s t && (kp s && kp t)) * (ν s * ν t) := by
  have g := ha.prod (fun t => bi (kp t) * ν t) (fun t => bi (kp t) * ν t) i (fun t h => by
    rw [show kp t = false from Bool.eq_false_iff.2 fun e => h (hk t e)]; exact Int.zero_mul _) (fun t h => by
    rw [show kp t = false from Bool.eq_false_iff.2 fun e => h (hk t e)]; exact Int.zero_mul _)
  rw [g]
  refine congr (congrArg _ (su_congr fun t => ?_)) ?_
  · have := bi_sq (kp t); grind
  · rw [← su_smul]
    refine su_congr fun s => ?_
    rw [← su_smul]
    refine su_congr fun t => ?_
    rw [bi_and, bi_and]; grind

/-- **The costs of all pairs of vertices of a part `kp` of the group `A`** -/
theorem rows_cost (ha : Ord I Ra) {z : Fin n → Bool} {j i : Nat} (hz : ∀ v, z v = true → J v = j) {f : Fin n → Fin m → Nat} (hf : ∀ v s, f v s < 3) {kp : Fin m → Bool} (hk : ∀ t, kp t = true → I t = i) :
    (su fun s => su fun t => bi (Ra s t && (kp s && kp t)) * ZZ Rb z f s t) ≤
      su fun v => su fun w => bi (Rb v w && (z v && z w)) * ((edb J I f j i 1 v * edb J I f j i 1 v + edb J I f j i 1 v * edb J I f j i 2 v + edb J I f j i 2 v * edb J I f j i 2 v - edb J I f j i 1 v - edb J I f j i 2 v)
        + su fun s => su fun t => bi (Ra s t && Nat.beq (I s) i) * skw (f v s) (f v t) (f w t)) := by
  have e : (su fun s => su fun t => bi (Ra s t && (kp s && kp t)) * ZZ Rb z f s t) =
      Q4 fun v w s t => bi (Rb v w && (z v && z w)) * (bi (Ra s t && (kp s && kp t)) * (skw (f v s) (f v t) (f w t) + twoc (f v s) (f v t))) := by
    rw [q4_out]
    refine su_congr fun s => su_congr fun t => ?_
    unfold ZZ
    rw [← su_smul]
    refine su_congr fun v => ?_
    rw [← su_smul]
    exact su_congr fun w => Int.mul_left_comm _ _ _
  rw [e, q4_fst]
  refine su_le fun v => su_le fun w => bi_mul_le fun r => ?_
  have zv := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 r).2).1
  have jv := hz v zv
  have k := edb_pairs (J := J) (I := I) (f := f) (j := j) (i := i) ha v
  refine Int.le_trans ?_ (Int.add_le_add_right k _)
  rw [← su_add]
  refine su_le fun s => ?_
  rw [← su_add]
  refine su_le fun t => ?_
  have n1 := skw_nonneg (f v s) (f v t) (f w t)
  have ed0 : ∀ c t, 0 ≤ ed J I f j i c v t := fun c t => ed_nonneg _ _ _
  have n2 := Int.mul_nonneg (bi_nonneg (Ra s t)) (Int.add_nonneg (Int.mul_nonneg (Int.add_nonneg (ed0 1 s) (ed0 2 s)) (Int.add_nonneg (ed0 1 t) (ed0 2 t))) (Int.mul_nonneg (ed0 2 s) (ed0 2 t)))
  have n3 := Int.mul_nonneg (bi_nonneg (Ra s t && Nat.beq (I s) i)) n1
  cases g : (Ra s t && (kp s && kp t))
  · rw [bi_false (p := false) rfl, Int.zero_mul]; omega
  · simp only [Bool.and_eq_true] at g
    have is := hk s g.2.1
    have it := hk t g.2.2
    have two : twoc (f v s) (f v t) = (ed J I f j i 1 v s + ed J I f j i 2 v s) * (ed J I f j i 1 v t + ed J I f j i 2 v t) + ed J I f j i 2 v s * ed J I f j i 2 v t := by
      have nz : ∀ x : Fin 3, bi (!Nat.beq x.val 0) = bi (Nat.beq x.val 1) + bi (Nat.beq x.val 2) := by decide
      unfold twoc
      rw [ed_val jv is, ed_val jv is, ed_val jv it, ed_val jv it, nz ⟨f v s, hf v s⟩, nz ⟨f v t, hf v t⟩]
    rw [g.1, is, Nat.beq_refl, bi_true (p := true) rfl, bi_true (p := true && true) rfl, two]
    omega
end
end BookCrossing.Stable
