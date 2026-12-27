import BookCrossing.Quad.Local
import BookCrossing.Quad.Sizes
import BookCrossing.Lower.Order
/-!
# Several wrong edges between two neighbouring groups

Let `B` and `A` be neighbouring groups of the two parts, and let `p` be the first vertex of `A`. We consider the edges with the page `f = 2` between `B` and the other vertices of `A` (`cells`).
They cost at least one crossing each, and in addition at least one for every two of them. If one vertex is missing in `B`, all these costs double.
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
def eda (c : Nat) (t : Fin m) : Int := su fun v => ed J I f j i c v t
/-- the number of cells of `v` -/
def cel (p : Fin m) (v : Fin n) : Int := su fun t => bi (!decide (p = t)) * ed J I f j i 2 v t

variable {J I f j i} {Rb : Fin n → Fin n → Bool} {Ra : Fin m → Fin m → Bool}
theorem ed_nonneg (c : Nat) (v : Fin n) (t : Fin m) : 0 ≤ ed J I f j i c v t := bi_nonneg _
theorem cel_nonneg (p : Fin m) (v : Fin n) : 0 ≤ cel J I f j i p v := su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (bi_nonneg _)
theorem ed_grp {c : Nat} {v : Fin n} {t : Fin m} (h : J v ≠ j ∨ I t ≠ i) : ed J I f j i c v t = 0 := by
  unfold ed
  rcases h with h | h
  · rw [beq_ne h, Bool.false_and]; rfl
  · rw [beq_ne h, Bool.false_and, Bool.and_false]; rfl

/-- the vertices before `t` that are not the first one -/
theorem cel_before (ha : Ord I Ra) {p : Fin m} (hp : lf Ra p = 0) (hi : I p = i) (v : Fin n) {s : Fin m} (hs : I s = i) (h0 : p ≠ s) :
    (su fun t => bi (Ra t s) * (bi (!decide (p = t)) * ed J I f j i 2 v t)) ≤ lf Ra s - 1 := by
  have r : Ra p s = true := by
    rcases ha.tot p s (hi.trans hs.symm) with g | g | g
    · exact absurd g h0
    · exact g
    · have := ha.lf_lt g; have := lf_nonneg (R := Ra) s; omega
  have e : lf Ra s - 1 = su fun t => bi (Ra t s) - bi (decide (p = t)) := by rw [su_sub, su_eq1]; rfl
  rw [e]
  refine su_le fun t => ?_
  by_cases g : p = t
  · subst g; rw [r, decide_eq_true rfl]; exact Int.le_of_eq (by rw [show bi (!true) = 0 from rfl, Int.zero_mul, Int.mul_zero]; rfl)
  · rw [decide_eq_false g, show bi (!false) = 1 from rfl, Int.one_mul, show bi false = 0 from rfl, Int.sub_zero]
    have := Int.mul_le_mul_of_nonneg_left (bi_01 (Nat.beq (J v) j && (Nat.beq (I t) i && Nat.beq (f v t) 2))).2 (bi_nonneg (Ra t s))
    unfold ed; omega
/-- the product of the numbers of cells of two vertices -/
theorem cel_mul (ha : Ord I Ra) {p : Fin m} (hp : lf Ra p = 0) (hi : I p = i) (v w : Fin n) :
    cel J I f j i p v * cel J I f j i p w ≤ (su fun s => su fun t => bi (Ra s t) * ed J I f j i 2 v t) + su fun s => su fun t => bi (Ra s t) * (ed J I f j i 2 v s * ed J I f j i 2 w t) := by
  unfold cel
  rw [ha.prod _ _ i (fun t ht => by rw [ed_grp (Or.inr ht), Int.mul_zero]) (fun t ht => by rw [ed_grp (Or.inr ht), Int.mul_zero])]
  -- the pairs `t ≤ s` with a cell `v s` and a cell `w t`
  have k1 : (su fun s => bi (!decide (p = s)) * ed J I f j i 2 v s * (bi (!decide (p = s)) * ed J I f j i 2 w s)) + (su fun s => su fun t => bi (Ra t s) * (bi (!decide (p = s)) * ed J I f j i 2 v s * (bi (!decide (p = t)) * ed J I f j i 2 w t))) ≤
      su fun s => su fun t => bi (Ra s t) * ed J I f j i 2 v t := by
    rw [← lf_sum, ← su_add]
    refine su_le fun s => ?_
    have e : (su fun t => bi (Ra t s) * (bi (!decide (p = s)) * ed J I f j i 2 v s * (bi (!decide (p = t)) * ed J I f j i 2 w t))) = bi (!decide (p = s)) * ed J I f j i 2 v s * su fun t => bi (Ra t s) * (bi (!decide (p = t)) * ed J I f j i 2 w t) := by
      rw [← su_smul]; exact su_congr fun t => Int.mul_left_comm _ _ _
    rw [e]
    have e0 := ed_nonneg (J := J) (I := I) (f := f) (j := j) (i := i) 2 v s
    by_cases h : I s = i ∧ p ≠ s
    · have k := cel_before (J := J) (f := f) (j := j) ha hp hi w h.1 h.2
      have k2 : ed J I f j i 2 w s ≤ 1 := (bi_01 _).2
      rw [decide_eq_false h.2, show bi (!false) = 1 from rfl, Int.one_mul, Int.one_mul, ← Int.mul_add, Int.mul_comm (lf Ra s)]
      exact Int.mul_le_mul_of_nonneg_left (by omega) e0
    · have z : bi (!decide (p = s)) * ed J I f j i 2 v s = 0 := by
        by_cases h1 : I s = i
        · have h2 : p = s := Decidable.byContradiction fun g => h ⟨h1, g⟩
          rw [decide_eq_true h2]; exact Int.zero_mul _
        · rw [ed_grp (Or.inr h1), Int.mul_zero]
      rw [z, Int.zero_mul, Int.zero_mul, Int.add_zero]
      exact Int.mul_nonneg (lf_nonneg s) e0
  have k2 : (su fun s => su fun t => bi (Ra s t) * (bi (!decide (p = s)) * ed J I f j i 2 v s * (bi (!decide (p = t)) * ed J I f j i 2 w t))) ≤ su fun s => su fun t => bi (Ra s t) * (ed J I f j i 2 v s * ed J I f j i 2 w t) := by
    refine su_le fun s => su_le fun t => bi_mul_le fun _ => ?_
    have b1 := bi_01 (!decide (p = s))
    have b2 := bi_01 (!decide (p = t))
    have e1 := ed_nonneg (J := J) (I := I) (f := f) (j := j) (i := i) 2 v s
    have e2 := ed_nonneg (J := J) (I := I) (f := f) (j := j) (i := i) 2 w t
    exact Int.mul_le_mul (by have := Int.mul_le_mul_of_nonneg_right b1.2 e1; omega) (by have := Int.mul_le_mul_of_nonneg_right b2.2 e2; omega) (Int.mul_nonneg b2.1 e2) e1
  have e3 : (su fun s => su fun t => bi (Ra s t) * (bi (!decide (p = s)) * ed J I f j i 2 v s * (bi (!decide (p = t)) * ed J I f j i 2 w t) + bi (!decide (p = s)) * ed J I f j i 2 w s * (bi (!decide (p = t)) * ed J I f j i 2 v t))) =
      (su fun s => su fun t => bi (Ra s t) * (bi (!decide (p = s)) * ed J I f j i 2 v s * (bi (!decide (p = t)) * ed J I f j i 2 w t))) + su fun s => su fun t => bi (Ra t s) * (bi (!decide (p = s)) * ed J I f j i 2 v s * (bi (!decide (p = t)) * ed J I f j i 2 w t)) := by
    rw [su_comm fun s t => bi (Ra t s) * (bi (!decide (p = s)) * ed J I f j i 2 v s * (bi (!decide (p = t)) * ed J I f j i 2 w t)), ← su_add]
    refine su_congr fun s => ?_
    rw [← su_add]
    exact su_congr fun t => by grind
  omega
/-- the cells of one vertex -/
theorem cel_sq (ha : Ord I Ra) {p : Fin m} (hp : lf Ra p = 0) (hi : I p = i) (v : Fin n) :
    cel J I f j i p v * (cel J I f j i p v + 1) ≤ 2 * su fun s => su fun t => bi (Ra s t) * ed J I f j i 2 v t := by
  have h := ha.prod (fun t => bi (!decide (p = t)) * ed J I f j i 2 v t) (fun t => bi (!decide (p = t)) * ed J I f j i 2 v t) i (fun t ht => by rw [ed_grp (Or.inr ht), Int.mul_zero]) (fun t ht => by rw [ed_grp (Or.inr ht), Int.mul_zero])
  have e0 : cel J I f j i p v = su fun t => bi (!decide (p = t)) * ed J I f j i 2 v t := rfl
  rw [← e0] at h
  have e1 : (su fun t => bi (!decide (p = t)) * ed J I f j i 2 v t * (bi (!decide (p = t)) * ed J I f j i 2 v t)) = cel J I f j i p v := su_congr fun t => by
    have k1 := bi_sq (!decide (p = t))
    have k2 : ed J I f j i 2 v t * ed J I f j i 2 v t = ed J I f j i 2 v t := bi_sq _
    grind
  have e2 : (su fun s => su fun t => bi (Ra s t) * (bi (!decide (p = s)) * ed J I f j i 2 v s * (bi (!decide (p = t)) * ed J I f j i 2 v t) + bi (!decide (p = s)) * ed J I f j i 2 v s * (bi (!decide (p = t)) * ed J I f j i 2 v t))) =
      2 * su fun s => bi (!decide (p = s)) * ed J I f j i 2 v s * su fun t => bi (Ra t s) * (bi (!decide (p = t)) * ed J I f j i 2 v t) := by
    rw [su_comm fun s t => bi (Ra s t) * (bi (!decide (p = s)) * ed J I f j i 2 v s * (bi (!decide (p = t)) * ed J I f j i 2 v t) + bi (!decide (p = s)) * ed J I f j i 2 v s * (bi (!decide (p = t)) * ed J I f j i 2 v t)), ← su_smul]
    refine su_congr fun s => ?_
    rw [← su_smul, ← su_smul]
    exact su_congr fun t => by grind
  have e3 : (su fun s => bi (!decide (p = s)) * ed J I f j i 2 v s * su fun t => bi (Ra t s) * (bi (!decide (p = t)) * ed J I f j i 2 v t)) + cel J I f j i p v ≤ su fun s => su fun t => bi (Ra s t) * ed J I f j i 2 v t := by
    rw [← lf_sum, e0, ← su_add]
    refine su_le fun s => ?_
    have e0 := ed_nonneg (J := J) (I := I) (f := f) (j := j) (i := i) 2 v s
    by_cases h : I s = i ∧ p ≠ s
    · have k := cel_before (J := J) (f := f) (j := j) ha hp hi v h.1 h.2
      rw [decide_eq_false h.2, show bi (!false) = 1 from rfl, Int.one_mul]
      have := Int.mul_le_mul_of_nonneg_left k e0
      grind
    · have z : bi (!decide (p = s)) * ed J I f j i 2 v s = 0 := by
        by_cases h1 : I s = i
        · have h2 : p = s := Decidable.byContradiction fun g => h ⟨h1, g⟩
          rw [decide_eq_true h2]; exact Int.zero_mul _
        · rw [ed_grp (Or.inr h1), Int.mul_zero]
      rw [z, Int.zero_mul, Int.zero_add]
      exact Int.mul_nonneg (lf_nonneg s) e0
  rw [e1, e2] at h
  grind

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

/-- **The cost of the cells.** `K v w` is what the words of a pair `v, w` cost, and `θ` is 1 if one vertex is missing in the group `B`. -/
theorem cells (hb : Ord J Rb) (ha : Ord I Ra) (hf : ∀ v s, f v s < 3) {p : Fin m} (hp : lf Ra p = 0) (hi : I p = i) {θ : Int} (hθ : 0 ≤ θ ∧ θ ≤ 1) (K : Fin n → Fin n → Int)
    (hK0 : ∀ v w, Rb v w = true → J v = j → 0 ≤ K v w)
    (hK : ∀ v w, Rb v w = true → J v = j → 1 ≤ cel J I f j i p v → 1 ≤ cel J I f j i p w →
      edb J I f j i 1 v * edb J I f j i 1 v + edb J I f j i 1 v * edb J I f j i 2 v + edb J I f j i 2 v * edb J I f j i 2 v - edb J I f j i 1 v - edb J I f j i 2 v ≤ K v w) :
    (1 + θ) * (su (cel J I f j i p) * (su (cel J I f j i p) + 1)) ≤
      2 * ((su fun t => lf Ra t * (eda J I f j i 2 t * eda J I f j i 2 t + eda J I f j i 2 t * eda J I f j i 1 t + θ * eda J I f j i 2 t)) +
        (su fun v => su fun w => bi (Rb v w && Nat.beq (J v) j) * K v w) + Q4 fun v w s t => bi (Rb v w && Nat.beq (J v) j) * (bi (Ra s t && Nat.beq (I s) i) * skw (f v s) (f v t) (f w t))) := by
  -- the edges at one vertex `t`
  have h1 : ∀ t, eda J I f j i 2 t * eda J I f j i 2 t + eda J I f j i 2 t * eda J I f j i 1 t + θ * eda J I f j i 2 t = (1 + θ) * eda J I f j i 2 t +
      su fun v => su fun w => bi (Rb v w) * (ed J I f j i 2 v t * (ed J I f j i 2 w t + ed J I f j i 1 w t) + (ed J I f j i 2 v t + ed J I f j i 1 v t) * ed J I f j i 2 w t) := by
    intro t
    have g := hb.prod (fun v => ed J I f j i 2 v t) (fun v => ed J I f j i 2 v t + ed J I f j i 1 v t) j (fun v hv => ed_grp (Or.inl hv)) (fun v hv => by rw [ed_grp (Or.inl hv), ed_grp (Or.inl hv)]; rfl)
    have e1 : (su fun v => ed J I f j i 2 v t + ed J I f j i 1 v t) = eda J I f j i 2 t + eda J I f j i 1 t := su_add _ _
    have e2 : (su fun v => ed J I f j i 2 v t * (ed J I f j i 2 v t + ed J I f j i 1 v t)) = eda J I f j i 2 t := su_congr fun v => by
      rw [Int.mul_add, ed_sq, ed_12, Int.add_zero]
    have e3 : (su fun v => ed J I f j i 2 v t) = eda J I f j i 2 t := rfl
    rw [e1, e2, e3] at g
    grind
  have h2 : (su fun t => lf Ra t * (eda J I f j i 2 t * eda J I f j i 2 t + eda J I f j i 2 t * eda J I f j i 1 t + θ * eda J I f j i 2 t)) =
      (1 + θ) * (su fun v => su fun s => su fun t => bi (Ra s t) * ed J I f j i 2 v t) +
        Q4 fun v w s t => bi (Rb v w) * (bi (Ra s t) * (ed J I f j i 2 v t * (ed J I f j i 2 w t + ed J I f j i 1 w t) + (ed J I f j i 2 v t + ed J I f j i 1 v t) * ed J I f j i 2 w t)) := by
    rw [su_congr fun t => congrArg (_ * ·) (h1 t), su_congr fun t => Int.mul_add _ _ _, su_add, q4_out]
    have e1 : (su fun t => lf Ra t * ((1 + θ) * eda J I f j i 2 t)) = (1 + θ) * su fun v => su fun s => su fun t => bi (Ra s t) * ed J I f j i 2 v t := by
      rw [su_congr fun t => Int.mul_left_comm _ _ _, su_smul]
      refine congrArg ((1 + θ) * ·) ?_
      have e : (su fun v => su fun s => su fun t => bi (Ra s t) * ed J I f j i 2 v t) = su fun v => su fun t => lf Ra t * ed J I f j i 2 v t := su_congr fun v => (lf_sum _).symm
      rw [e, su_comm fun v t => lf Ra t * ed J I f j i 2 v t]
      exact su_congr fun t => (su_smul _ _).symm
    rw [e1, lf_sum]
    refine congrArg (HAdd.hAdd (α := Int) _) (su_congr fun s => su_congr fun t => ?_)
    rw [← su_smul]
    refine su_congr fun v => ?_
    rw [← su_smul]
    exact su_congr fun w => Int.mul_left_comm _ _ _
  -- one pair `v, w`
  have h3 : ∀ v w, bi (Rb v w) * (2 * (cel J I f j i p v * cel J I f j i p w)) ≤
      (su fun s => su fun t => bi (Rb v w) * (bi (Ra s t) * (ed J I f j i 2 v t * (ed J I f j i 2 w t + ed J I f j i 1 w t) + (ed J I f j i 2 v t + ed J I f j i 1 v t) * ed J I f j i 2 w t))) +
        bi (Rb v w && Nat.beq (J v) j) * K v w + su fun s => su fun t => bi (Rb v w && Nat.beq (J v) j) * (bi (Ra s t && Nat.beq (I s) i) * skw (f v s) (f v t) (f w t)) := by
    intro v w
    have ed0 := fun c v t => ed_nonneg (J := J) (I := I) (f := f) (j := j) (i := i) c v t
    have m0 : 0 ≤ su fun s => su fun t => bi (Rb v w) * (bi (Ra s t) * (ed J I f j i 2 v t * (ed J I f j i 2 w t + ed J I f j i 1 w t) + (ed J I f j i 2 v t + ed J I f j i 1 v t) * ed J I f j i 2 w t)) :=
      su_nonneg fun s => su_nonneg fun t => Int.mul_nonneg (bi_nonneg _) (Int.mul_nonneg (bi_nonneg _) (Int.add_nonneg (Int.mul_nonneg (ed0 _ _ _) (Int.add_nonneg (ed0 _ _ _) (ed0 _ _ _))) (Int.mul_nonneg (Int.add_nonneg (ed0 _ _ _) (ed0 _ _ _)) (ed0 _ _ _))))
    have s0 : 0 ≤ su fun s => su fun t => bi (Rb v w && Nat.beq (J v) j) * (bi (Ra s t && Nat.beq (I s) i) * skw (f v s) (f v t) (f w t)) :=
      su_nonneg fun s => su_nonneg fun t => Int.mul_nonneg (bi_nonneg _) (Int.mul_nonneg (bi_nonneg _) (skw_nonneg _ _ _))
    have k0 : 0 ≤ bi (Rb v w && Nat.beq (J v) j) * K v w := bi_mul_nonneg fun r => by
      have r := Bool.and_eq_true_iff.1 r
      exact hK0 v w r.1 (Nat.eq_of_beq_eq_true r.2)
    by_cases g : Rb v w = true ∧ 1 ≤ cel J I f j i p v ∧ 1 ≤ cel J I f j i p w
    · obtain ⟨g1, g2, g3⟩ := g
      have jv : J v = j := Decidable.byContradiction fun e => by
        have : cel J I f j i p v = 0 := su_zero fun t => by rw [ed_grp (Or.inl e), Int.mul_zero]
        omega
      have jw : J w = j := (hb.grp v w g1).symm.trans jv
      have k1 := hK v w g1 jv g2 g3
      have k2 := edb_pairs (J := J) (f := f) (j := j) (i := i) ha v
      have k3 := cel_mul (J := J) (f := f) (j := j) ha hp hi v w
      rw [g1, jv, Nat.beq_refl, bi_true (p := true && true) rfl, bi_true (p := true) rfl]
      simp only [Int.one_mul]
      have k4 : 2 * ((su fun s => su fun t => bi (Ra s t) * ed J I f j i 2 v t) + su fun s => su fun t => bi (Ra s t) * (ed J I f j i 2 v s * ed J I f j i 2 w t)) ≤
          (su fun s => su fun t => bi (Ra s t) * (ed J I f j i 2 v t * (ed J I f j i 2 w t + ed J I f j i 1 w t) + (ed J I f j i 2 v t + ed J I f j i 1 v t) * ed J I f j i 2 w t)) +
            (su fun s => su fun t => bi (Ra s t) * ((ed J I f j i 1 v s + ed J I f j i 2 v s) * (ed J I f j i 1 v t + ed J I f j i 2 v t) + ed J I f j i 2 v s * ed J I f j i 2 v t)) +
            su fun s => su fun t => bi (Ra s t && Nat.beq (I s) i) * skw (f v s) (f v t) (f w t) := by
        rw [← su_add, ← su_smul, ← su_add, ← su_add]
        refine su_le fun s => ?_
        rw [← su_add, ← su_smul, ← su_add, ← su_add]
        refine su_le fun t => ?_
        by_cases e : Ra s t = true ∧ I s = i
        · have it : I t = i := (ha.grp s t e.1).symm.trans e.2
          have two : ∀ x : Nat, x < 3 → bi (Nat.beq x 1) + bi (Nat.beq x 2) = bi (!Nat.beq x 0) := fun x hx => by
            rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;> rfl
          have l := skw_local ⟨f v s, hf v s⟩ ⟨f v t, hf v t⟩ ⟨f w t, hf w t⟩
          have l : 2 * bi (Nat.beq (f v t) 2) + 2 * (bi (Nat.beq (f v s) 2) * bi (Nat.beq (f w t) 2)) ≤ skw (f v s) (f v t) (f w t) + (bi (!Nat.beq (f v s) 0) * bi (!Nat.beq (f v t) 0) + bi (Nat.beq (f v s) 2) * bi (Nat.beq (f v t) 2)) +
            (bi (Nat.beq (f v t) 2) * (bi (Nat.beq (f w t) 2) + bi (Nat.beq (f w t) 1)) + (bi (Nat.beq (f v t) 2) + bi (Nat.beq (f v t) 1)) * bi (Nat.beq (f w t) 2)) := l
          rw [e.1, e.2, Nat.beq_refl, bi_true (p := true && true) rfl, bi_true (p := true) rfl]
          simp only [Int.one_mul]
          rw [ed_val jv e.2, ed_val jv e.2, ed_val jv it, ed_val jv it, ed_val jw it, ed_val jw it, two _ (hf v s), two _ (hf v t)]
          omega
        · have z : bi (Ra s t) = 0 ∨ I s ≠ i := by
            cases r : Ra s t
            · exact Or.inl rfl
            · exact Or.inr fun q => e ⟨r, q⟩
          have s1 : 0 ≤ bi (Ra s t && Nat.beq (I s) i) * skw (f v s) (f v t) (f w t) := Int.mul_nonneg (bi_nonneg _) (skw_nonneg _ _ _)
          rcases z with z | z
          · rw [z]; simp only [Int.zero_mul]; omega
          · by_cases r : Ra s t = true
            · have it : I t ≠ i := fun q => z ((ha.grp s t r).trans q)
              rw [ed_grp (Or.inr z), ed_grp (Or.inr z), ed_grp (c := 2) (v := v) (Or.inr it), ed_grp (c := 1) (v := v) (Or.inr it), ed_grp (c := 2) (v := w) (Or.inr it), ed_grp (c := 1) (v := w) (Or.inr it)]
              simp only [Int.zero_mul, Int.add_zero]
              omega
            · rw [bi_false (Bool.eq_false_iff.2 r)]; simp only [Int.zero_mul]; omega
      omega
    · have z : bi (Rb v w) * (2 * (cel J I f j i p v * cel J I f j i p w)) = 0 := by
        cases r : Rb v w
        · exact Int.zero_mul _
        · have c1 := cel_nonneg (J := J) (I := I) (f := f) (j := j) (i := i) p v
          have c2 := cel_nonneg (J := J) (I := I) (f := f) (j := j) (i := i) p w
          rcases (by have : ¬ (1 ≤ cel J I f j i p v ∧ 1 ≤ cel J I f j i p w) := fun q => g ⟨r, q⟩
                     omega : cel J I f j i p v = 0 ∨ cel J I f j i p w = 0) with q | q <;> rw [q] <;> simp
      rw [z]; omega
  -- all pairs
  have h4 := su_le fun v => su_le (h3 v)
  simp only [su_add] at h4
  have h5 := hb.prod (cel J I f j i p) (cel J I f j i p) j (fun v hv => su_zero fun t => by rw [ed_grp (Or.inl hv), Int.mul_zero]) (fun v hv => su_zero fun t => by rw [ed_grp (Or.inl hv), Int.mul_zero])
  have h6 := su_le fun v => cel_sq (J := J) (f := f) (j := j) ha hp hi v
  rw [su_smul] at h6
  have h7 : (su fun v => cel J I f j i p v * (cel J I f j i p v + 1)) = (su fun v => cel J I f j i p v * cel J I f j i p v) + su (cel J I f j i p) := by
    rw [← su_add]; exact su_congr fun v => by rw [Int.mul_add, Int.mul_one]
  have h8 : (su fun v => su fun w => bi (Rb v w) * (cel J I f j i p v * cel J I f j i p w + cel J I f j i p v * cel J I f j i p w)) = su fun v => su fun w => bi (Rb v w) * (2 * (cel J I f j i p v * cel J I f j i p w)) :=
    su_congr fun v => su_congr fun w => by rw [← Int.two_mul]
  have h9 : 0 ≤ su fun v => su fun w => bi (Rb v w) * (2 * (cel J I f j i p v * cel J I f j i p w)) :=
    su_nonneg fun v => su_nonneg fun w => Int.mul_nonneg (bi_nonneg _) (Int.mul_nonneg (by decide) (Int.mul_nonneg (cel_nonneg p v) (cel_nonneg p w)))
  rw [h8] at h5
  rw [h7] at h6
  rw [h2]
  dsimp only [Q4]
  generalize (su fun v => su fun w => bi (Rb v w) * (2 * (cel J I f j i p v * cel J I f j i p w))) = P at *
  generalize (su fun v => su fun s => su fun t => bi (Ra s t) * ed J I f j i 2 v t) = S at *
  generalize (su fun v => cel J I f j i p v * cel J I f j i p v) = C2 at *
  generalize su (cel J I f j i p) = N at *
  have a1 := Int.mul_le_mul_of_nonneg_left h6 (by omega : 0 ≤ 1 + θ)
  have a2 := Int.mul_le_mul_of_nonneg_right (by omega : 1 + θ ≤ 2) h9
  have a3 : (1 + θ) * (N * (N + 1)) = (1 + θ) * (C2 + N) + (1 + θ) * P := by
    have : N * (N + 1) = C2 + N + P := by rw [Int.mul_add, h5]; omega
    rw [this, Int.mul_add]
  have a4 : (1 + θ) * (2 * S) = 2 * ((1 + θ) * S) := by grind
  omega
end
end BookCrossing.Stable
