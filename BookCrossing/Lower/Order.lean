import BookCrossing.Quad.Order
/-!
# More about vertices ordered within their groups
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {n : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool}
/-- the product of two sums over a group -/
theorem Ord.prod (h : Ord J R) (A B : Fin n → Int) (c : Nat) (hA : ∀ w, J w ≠ c → A w = 0) (hB : ∀ w, J w ≠ c → B w = 0) :
    su A * su B = (su fun v => A v * B v) + su fun v => su fun w => bi (R v w) * (A v * B w + B v * A w) := by
  have key : ∀ v w, A v * B w = bi (decide (v = w)) * (A v * B w) + (bi (R v w) * (A v * B w) + bi (R w v) * (A v * B w)) := by
    intro v w
    by_cases e : J v = c ∧ J w = c
    · have g := h.three v w
      rw [bi_true (p := Nat.beq (J w) (J v)) (by rw [e.1, e.2]; exact Nat.beq_refl _)] at g
      grind
    · have z : A v * B w = 0 := by
        by_cases e1 : J v = c
        · rw [hB w fun e2 => e ⟨e1, e2⟩, Int.mul_zero]
        · rw [hA v e1, Int.zero_mul]
      rw [z]; simp only [Int.mul_zero, Int.add_zero]
  have e1 : (su fun v => su fun w => bi (R w v) * (A v * B w)) = su fun v => su fun w => bi (R v w) * (B v * A w) := by
    rw [su_comm fun v w => bi (R w v) * (A v * B w)]
    exact su_congr fun v => su_congr fun w => by rw [Int.mul_comm (A w)]
  rw [← su_mul, su_congr fun v => (su_congr (key v)).trans ((su_add _ _).trans (congrArg (_ + ·) (su_add _ _))), su_add, su_add, e1,
    su_congr fun v => su_eq v fun w => A v * B w, ← su_add]
  refine congrArg (_ + ·) (su_congr fun v => ?_)
  rw [← su_add]
  exact su_congr fun w => by rw [← Int.mul_add]
/-- vertices that come first have fewer vertices before them -/
theorem Ord.lf_lt (h : Ord J R) {v w : Fin n} (r : R v w = true) : lf R v + 1 ≤ lf R w := by
  have e : lf R v + 1 = su fun u => bi (R u v) + bi (decide (v = u)) := by rw [su_add, su_eq1]; rfl
  rw [e]
  refine su_le fun u => ?_
  by_cases g : v = u
  · subst g; rw [h.irr, r, bi_true (decide_eq_true rfl)]; decide
  · rw [bi_false (decide_eq_false g), Int.add_zero]
    exact bi_le fun q => h.tra _ _ _ q r
theorem Ord.rg_lt (h : Ord J R) {v w : Fin n} (r : R v w = true) : rg R w + 1 ≤ rg R v := h.rev.lf_lt r
/-- the order from the numbers of vertices before -/
theorem Ord.of_lf (h : Ord J R) {v w : Fin n} (e : J v = J w) (l : lf R v < lf R w) : R v w = true := by
  rcases h.tot v w e with g | g | g
  · subst g; omega
  · exact g
  · have := h.lf_lt g; omega
/-- there is a first vertex in the group of `v` -/
theorem Ord.exists_first (h : Ord J R) (v : Fin n) : ∃ u, J u = J v ∧ lf R u = 0 := by
  have key : ∀ (k : Nat) (v : Fin n), lf R v ≤ k → ∃ u, J u = J v ∧ lf R u = 0 := by
    intro k
    induction k with
    | zero => exact fun v hv => ⟨v, rfl, by have := lf_nonneg (R := R) v; omega⟩
    | succ k ih =>
      intro v hv
      by_cases g : lf R v = 0
      · exact ⟨v, rfl, g⟩
      · obtain ⟨u, hu⟩ := su_exists (P := fun w => R w v) (by have := lf_nonneg (R := R) v; unfold lf at this g; omega)
        have := h.lf_lt hu
        obtain ⟨x, h1, h2⟩ := ih u (by omega)
        exact ⟨x, h1.trans (h.grp _ _ hu), h2⟩
  exact key (lf R v).toNat v (by have := lf_nonneg (R := R) v; omega)
/-- the first vertex of a group comes before the others -/
theorem Ord.first (h : Ord J R) {p t : Fin n} (hp : lf R p = 0) (e : J t = J p) (ht : 1 ≤ lf R t) : R p t = true := h.of_lf e.symm (by omega)
theorem Ord.first_unique (h : Ord J R) {p t : Fin n} (hp : lf R p = 0) (e : J t = J p) (ht : lf R t = 0) : t = p := by
  rcases h.tot t p e with g | g | g
  · exact g
  · have := h.lf_lt g; have := lf_nonneg (R := R) t; omega
  · have := h.lf_lt g; have := lf_nonneg (R := R) p; omega
/-- few vertices of a group have a small rank -/
theorem Ord.few_lt (h : Ord J R) (c : Nat) {K : Int} (hK : 0 ≤ K) : (su fun v => bi (Nat.beq (J v) c && decide (lf R v < K))) ≤ 2 * K := by
  rcases (by omega : K = 0 ∨ 1 ≤ K) with e | e
  · subst e
    refine Int.le_of_eq (su_zero fun v => bi_false ?_)
    rw [decide_eq_false (by have := lf_nonneg (R := R) v; omega), Bool.and_false]
  · have := h.few (fun v => Nat.beq (J v) c && decide (lf R v < K)) c (fun v r => Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.1 r).1) (k := 1) (K := 2 * K) (by decide) (by omega) fun v r => by
      have := of_decide_eq_true (Bool.and_eq_true_iff.1 r).2; omega
    omega
/-- many vertices of a group have a large rank -/
theorem Ord.many (h : Ord J R) (c : Nat) {K : Int} (hK : 0 ≤ K) : gs J c - 2 * K ≤ su fun v => bi (Nat.beq (J v) c && decide (K ≤ lf R v)) := by
  have h1 := h.few_lt c hK
  have h2 : gs J c = (su fun v => bi (Nat.beq (J v) c && decide (lf R v < K))) + su fun v => bi (Nat.beq (J v) c && decide (K ≤ lf R v)) := by
    unfold gs
    rw [← su_add]
    refine su_congr fun v => ?_
    by_cases g : K ≤ lf R v
    · rw [decide_eq_true g, decide_eq_false (by omega), Bool.and_false, Bool.and_true, bi_false rfl]; omega
    · rw [decide_eq_false g, decide_eq_true (by omega), Bool.and_false, Bool.and_true, bi_false (p := false) rfl]; omega
  omega
/-- `Σ lf t · G t` as a sum over pairs -/
theorem lf_sum (G : Fin n → Int) : (su fun t => lf R t * G t) = su fun s => su fun t => bi (R s t) * G t := by
  rw [su_comm fun s t => bi (R s t) * G t]
  exact su_congr fun t => (su_smul' _ _).symm
end
end BookCrossing.Stable
