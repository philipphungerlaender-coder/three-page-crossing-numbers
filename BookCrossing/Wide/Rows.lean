import BookCrossing.Quad.Local
import BookCrossing.Surplus.Word
/-!
# The cells of a part of a group

Let `z` be a part of the group `B`. The edges with `f = 2` between `z` and the group `A` are called cells. `ZZ` is what the cells of two vertices `s`, `t` of `A` cost together, and `rows_cost` compares the sum of these costs for all pairs of vertices of a part of `A`
with the words of the vertices in `z`. `skw_local` is the inequality for one edge of each of two vertices in `z`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- the additional crossings of two vertices `v, w` of `B` and two vertices `s, t` of `A`; `x, y, z` belong to the edges `v s`, `v t`, `w t` -/
def skw (x y z : Nat) : Int := wh (slk y x z) 1 + wh (slk y x z && Nat.beq x z) 1
theorem skw_nonneg (x y z : Nat) : 0 ≤ skw x y z := by
  have h : ∀ p : Bool, 0 ≤ wh p 1 := by intro p; cases p <;> decide
  exact Int.add_nonneg (h _) (h _)
/-- the local inequality for two vertices of each group -/
theorem skw_local : ∀ x y z : Fin 3, 2 * bi (Nat.beq y.val 2) + 2 * (bi (Nat.beq x.val 2) * bi (Nat.beq z.val 2)) ≤
    skw x.val y.val z.val + (bi (!Nat.beq x.val 0) * bi (!Nat.beq y.val 0) + bi (Nat.beq x.val 2) * bi (Nat.beq y.val 2)) +
      (bi (Nat.beq y.val 2) * (bi (Nat.beq z.val 2) + bi (Nat.beq z.val 1)) + (bi (Nat.beq y.val 2) + bi (Nat.beq y.val 1)) * bi (Nat.beq z.val 2)) := by decide +kernel

section
variable {n m : Nat} (J : Fin n → Nat) (I : Fin m → Nat) (f : Fin n → Fin m → Nat) (j i : Nat)
/-- the edge `v t` between the groups `j` and `i` has the page `f = c` -/
def ed (c : Nat) (v : Fin n) (t : Fin m) : Int := bi (Nat.beq (J v) j && (Nat.beq (I t) i && Nat.beq (f v t) c))
/-- the number of edges with `f = c` at `v` and at `t` -/
def edb (c : Nat) (v : Fin n) : Int := su fun t => ed J I f j i c v t

variable {J I f j i} {Rb : Fin n → Fin n → Bool} {Ra : Fin m → Fin m → Bool}
theorem ed_nonneg (c : Nat) (v : Fin n) (t : Fin m) : 0 ≤ ed J I f j i c v t := bi_nonneg _
theorem ed_grp {c : Nat} {v : Fin n} {t : Fin m} (h : J v ≠ j ∨ I t ≠ i) : ed J I f j i c v t = 0 := by
  unfold ed
  rcases h with h | h
  · rw [beq_ne h, Bool.false_and]; rfl
  · rw [beq_ne h, Bool.false_and, Bool.and_false]; rfl

theorem ed_sq (c : Nat) (v : Fin n) (t : Fin m) : ed J I f j i c v t * ed J I f j i c v t = ed J I f j i c v t := bi_sq _
theorem ed_12 (v : Fin n) (t : Fin m) : ed J I f j i 2 v t * ed J I f j i 1 v t = 0 := by
  unfold ed
  by_cases h : f v t = 2
  · rw [h, show Nat.beq 2 1 = false from rfl, Bool.and_false, Bool.and_false]; exact Int.mul_zero _
  · rw [beq_ne h, Bool.and_false, Bool.and_false]; exact Int.zero_mul _
/-- the edge of two vertices of the groups -/
theorem ed_val {v : Fin n} {t : Fin m} (hv : J v = j) (ht : I t = i) (c : Nat) : ed J I f j i c v t = bi (Nat.beq (f v t) c) := by
  unfold ed; rw [hv, ht, Nat.beq_refl, Nat.beq_refl, Bool.true_and, Bool.true_and]
/-- the numbers of pairs of wrong edges at one vertex -/
theorem edb_pairs (ha : Ord I Ra) (v : Fin n) :
    (su fun s => su fun t => bi (Ra s t) * ((ed J I f j i 1 v s + ed J I f j i 2 v s) * (ed J I f j i 1 v t + ed J I f j i 2 v t) + ed J I f j i 2 v s * ed J I f j i 2 v t)) ≤
      edb J I f j i 1 v * edb J I f j i 1 v + edb J I f j i 1 v * edb J I f j i 2 v + edb J I f j i 2 v * edb J I f j i 2 v - edb J I f j i 1 v - edb J I f j i 2 v := by
  have z : ∀ c t, I t ≠ i → ed J I f j i c v t = 0 := fun c t ht => ed_grp (Or.inr ht)
  have g1 := ha.prod (fun t => ed J I f j i 1 v t + ed J I f j i 2 v t) (fun t => ed J I f j i 1 v t + ed J I f j i 2 v t) i (fun t ht => by rw [z 1 t ht, z 2 t ht]; rfl) (fun t ht => by rw [z 1 t ht, z 2 t ht]; rfl)
  have g2 := ha.prod (fun t => ed J I f j i 2 v t) (fun t => ed J I f j i 2 v t) i (fun t ht => z 2 t ht) (fun t ht => z 2 t ht)
  have e1 : (su fun t => ed J I f j i 1 v t + ed J I f j i 2 v t) = edb J I f j i 1 v + edb J I f j i 2 v := su_add _ _
  have e2 : (su fun t => ed J I f j i 2 v t) = edb J I f j i 2 v := rfl
  have e3 : (su fun t => (ed J I f j i 1 v t + ed J I f j i 2 v t) * (ed J I f j i 1 v t + ed J I f j i 2 v t)) = edb J I f j i 1 v + edb J I f j i 2 v := by
    rw [← e1]
    refine su_congr fun t => ?_
    have h1 := ed_sq (J := J) (I := I) (f := f) (j := j) (i := i) 1 v t
    have h2 := ed_sq (J := J) (I := I) (f := f) (j := j) (i := i) 2 v t
    have h3 := ed_12 (J := J) (I := I) (f := f) (j := j) (i := i) v t
    grind
  have e4 : (su fun t => ed J I f j i 2 v t * ed J I f j i 2 v t) = edb J I f j i 2 v := su_congr fun t => ed_sq 2 v t
  have e5 : 2 * (su fun s => su fun t => bi (Ra s t) * ((ed J I f j i 1 v s + ed J I f j i 2 v s) * (ed J I f j i 1 v t + ed J I f j i 2 v t) + ed J I f j i 2 v s * ed J I f j i 2 v t)) =
      (su fun s => su fun t => bi (Ra s t) * ((ed J I f j i 1 v s + ed J I f j i 2 v s) * (ed J I f j i 1 v t + ed J I f j i 2 v t) + (ed J I f j i 1 v s + ed J I f j i 2 v s) * (ed J I f j i 1 v t + ed J I f j i 2 v t))) +
        su fun s => su fun t => bi (Ra s t) * (ed J I f j i 2 v s * ed J I f j i 2 v t + ed J I f j i 2 v s * ed J I f j i 2 v t) := by
    rw [← su_smul, ← su_add]
    refine su_congr fun s => ?_
    rw [← su_smul, ← su_add]
    exact su_congr fun t => by grind
  rw [e1, e3] at g1
  rw [e2, e4] at g2
  have k : edb J I f j i 1 v ≤ edb J I f j i 1 v * edb J I f j i 1 v := by
    have h0 : 0 ≤ edb J I f j i 1 v := su_nonneg fun _ => ed_nonneg _ _ _
    rcases (by omega : edb J I f j i 1 v = 0 ∨ 1 ≤ edb J I f j i 1 v) with h | h
    · rw [h]; decide
    · have := Int.mul_le_mul_of_nonneg_left h h0; omega
  grind

end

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
