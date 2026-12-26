import BookCrossing.Any.Bounds
import BookCrossing.Value.Words
/-!
# The loss at the vertices of one part

`E q` and `F q` are the numbers of wrong edges of the two types at the vertex `q`, and `y w`, `x v` are the numbers of wrong edges to the left and to the right neighbour.
Every wrong edge at `q` loses `y w` for all `w` on the right of `q`, or `x v` for all `v` on the left. The words of the pairs `v, w` gain at least as much, apart from the slack `t`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- error for a vertex with `n` wrong edges on one side of it, but only `l` vertices -/
def er (n l : Int) : Int := bi (decide (l < n)) * (n * n)
theorem er_nonneg (n l : Int) : 0 ≤ er n l := Int.mul_nonneg (bi_nonneg _) (mul_self_nonneg _)

theorem one_vertex {z n l : Int} (hz : 0 ≤ z) (_hn : 0 ≤ n) (hl : 0 ≤ l) (h0 : l = 0 → n ≤ 0) : 2 * (z * n) ≤ l * (z * z + z) + er n l := by
  have s := le_sq hz
  unfold er
  by_cases h : l < n
  · rw [bi_true (decide_eq_true h), Int.one_mul]
    have l1 : 1 ≤ l := by
      rcases (by omega : l = 0 ∨ 1 ≤ l) with r | r
      · have := h0 r; omega
      · exact r
    have h1 := mul_self_nonneg (z - n)
    have h2 := Int.mul_nonneg (by omega : 0 ≤ l - 1) (by omega : 0 ≤ z * z + z)
    grind
  · rw [bi_false (decide_eq_false h), Int.zero_mul]
    have h1 := Int.mul_nonneg hz (by omega : 0 ≤ l - n)
    have h2 := Int.mul_nonneg hl (by omega : 0 ≤ z * z - z)
    grind

section
variable {n : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool}
/-- number of wrong edges on the left of `w` -/
def nl (R : Fin n → Fin n → Bool) (E : Fin n → Int) (w : Fin n) : Int := su fun q => bi (R q w) * E q
theorem nl_nonneg {E : Fin n → Int} (hE : ∀ q, 0 ≤ E q) (w : Fin n) : 0 ≤ nl R E w := su_nonneg fun q => Int.mul_nonneg (bi_nonneg _) (hE q)
theorem nl_le {E : Fin n → Int} (hE : ∀ q, 0 ≤ E q) (w : Fin n) : nl R E w ≤ su E := su_le fun q => by
  have := Int.mul_le_mul_of_nonneg_right (bi_01 (R q w)).2 (hE q); omega
theorem one_le_su {E : Fin n → Int} (hE : ∀ q, 0 ≤ E q) (q : Fin n) : E q ≤ su E := by
  rw [← su_eq q E]
  refine su_le fun j => ?_
  have := Int.mul_le_mul_of_nonneg_right (bi_01 (decide (q = j))).2 (hE j); omega
theorem nl_lf {E : Fin n → Int} (hE : ∀ q, 0 ≤ E q) (w : Fin n) : nl R E w ≤ su E * lf R w := by
  unfold nl lf
  rw [← su_smul]
  refine su_le fun q => ?_
  have := Int.mul_le_mul_of_nonneg_left (one_le_su hE q) (bi_nonneg (R q w))
  rw [Int.mul_comm (su E)]; exact this

/-- the error for both types -/
def err (R : Fin n → Fin n → Bool) (E F : Fin n → Int) : Int := (su fun w => er (nl R E w) (lf R w)) + su fun v => er (nl (fun x y => R y x) F v) (rg R v)

theorem half_sum (E y z : Fin n → Int) (hE : ∀ q, 0 ≤ E q) (hz : ∀ w, 0 ≤ z w) :
    2 * (su fun q => E q * su fun w => bi (R q w) * y w) ≤ 2 * (su fun q => E q * su fun w => bi (R q w) * (y w - z w)) + (su fun w => lf R w * (z w * z w + z w)) + su fun w => er (nl R E w) (lf R w) := by
  have e1 : (su fun q => E q * su fun w => bi (R q w) * y w) = (su fun q => E q * su fun w => bi (R q w) * (y w - z w)) + su fun q => E q * su fun w => bi (R q w) * z w := by
    rw [← su_add]
    refine su_congr fun q => ?_
    rw [← Int.mul_add, ← su_add]
    exact congrArg _ (su_congr fun w => by rw [← Int.mul_add]; exact congrArg _ (by omega))
  have e2 : (su fun q => E q * su fun w => bi (R q w) * z w) = su fun w => z w * nl R E w := by
    rw [su_congr fun q => (su_smul (E q) _).symm, su_comm fun q w => E q * (bi (R q w) * z w)]
    refine su_congr fun w => ?_
    unfold nl
    rw [← su_smul]
    exact su_congr fun q => by grind
  have h : 2 * (su fun w => z w * nl R E w) ≤ (su fun w => lf R w * (z w * z w + z w)) + su fun w => er (nl R E w) (lf R w) := by
    rw [← su_smul, ← su_add]
    refine su_le fun w => one_vertex (hz w) (nl_nonneg hE w) (lf_nonneg w) fun r => ?_
    have := nl_lf (R := R) hE w
    rw [r, Int.mul_zero] at this; exact this
  rw [e1, e2]; omega

theorem pos_two {x y t : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    (pos (y - t) * pos (y - t) + pos (y - t)) + (pos (x - t) * pos (x - t) + pos (x - t)) ≤ pos (x + y - t) * pos (x + y - t) + pos (x + y - t) := by
  have a1 := pos_nonneg (y - t)
  have a2 := pos_nonneg (x - t)
  have a3 : pos (y - t) + pos (x - t) ≤ pos (x + y - t) := by unfold pos; split <;> split <;> split <;> omega
  have a4 := Int.mul_le_mul a3 a3 (by omega) (pos_nonneg _)
  have a5 := Int.mul_nonneg a1 a2
  grind

/-- **The loss.** -/
theorem loss_sum (x y E F t : Fin n → Int) (ht : ∀ v w, R v w = true → t v = t w) (ht0 : ∀ v, 0 ≤ t v) (hx : ∀ v, 0 ≤ x v) (hy : ∀ v, 0 ≤ y v) (hE : ∀ v, 0 ≤ E v) (hF : ∀ v, 0 ≤ F v) :
    2 * (su fun q => E q * su fun w => bi (R q w) * y w) + 2 * (su fun w => F w * su fun v => bi (R v w) * x v) ≤
      2 * (su fun q => E q * su fun w => bi (R q w) * (y w - pos (y w - t w))) + 2 * (su fun w => F w * su fun v => bi (R v w) * (x v - pos (x v - t v)))
        + (su fun v => su fun w => bi (R v w) * (pos (x v + y w - t v) * pos (x v + y w - t v) + pos (x v + y w - t v))) + err R E F := by
  have h1 := half_sum (R := R) E y (fun w => pos (y w - t w)) hE fun w => pos_nonneg _
  have h2 := half_sum (R := fun x y => R y x) F x (fun v => pos (x v - t v)) hF fun v => pos_nonneg _
  have h3 : (su fun w => lf R w * (pos (y w - t w) * pos (y w - t w) + pos (y w - t w))) + (su fun v => rg R v * (pos (x v - t v) * pos (x v - t v) + pos (x v - t v))) ≤
      su fun v => su fun w => bi (R v w) * (pos (x v + y w - t v) * pos (x v + y w - t v) + pos (x v + y w - t v)) := by
    have e1 : (su fun w => lf R w * (pos (y w - t w) * pos (y w - t w) + pos (y w - t w))) = su fun v => su fun w => bi (R v w) * (pos (y w - t w) * pos (y w - t w) + pos (y w - t w)) := by
      rw [su_comm fun v w => bi (R v w) * (pos (y w - t w) * pos (y w - t w) + pos (y w - t w))]
      exact su_congr fun w => (su_smul' _ _).symm
    have e2 : (su fun v => rg R v * (pos (x v - t v) * pos (x v - t v) + pos (x v - t v))) = su fun v => su fun w => bi (R v w) * (pos (x v - t v) * pos (x v - t v) + pos (x v - t v)) :=
      su_congr fun v => (su_smul' _ _).symm
    rw [e1, e2, ← su_add]
    refine su_le fun v => ?_
    rw [← su_add]
    refine su_le fun w => ?_
    rw [← Int.mul_add]
    exact bi_mul_le fun r => by rw [← ht v w r]; exact pos_two (hx v) (hy w) (ht0 v)
  have e3 : (su fun w => lf (fun x y => R y x) w * (pos (x w - t w) * pos (x w - t w) + pos (x w - t w))) = su fun v => rg R v * (pos (x v - t v) * pos (x v - t v) + pos (x v - t v)) := rfl
  have e4 : (su fun w => er (nl (fun x y => R y x) F w) (lf (fun x y => R y x) w)) = su fun v => er (nl (fun x y => R y x) F v) (rg R v) := rfl
  unfold err
  omega

/-! ## The error -/
theorem er_small {E : Fin n → Int} (hE : ∀ q, 0 ≤ E q) (h : su E ≤ 1) (w : Fin n) : er (nl R E w) (lf R w) = 0 := by
  have h1 := nl_le (R := R) hE w
  have h2 := nl_lf (R := R) hE w
  have h3 := Int.mul_le_mul_of_nonneg_right h (lf_nonneg (R := R) w)
  unfold er
  rw [bi_false (decide_eq_false (by omega)), Int.zero_mul]
theorem err_small {E F : Fin n → Int} (hE : ∀ q, 0 ≤ E q) (hF : ∀ q, 0 ≤ F q) (h : su E ≤ 1) (h' : su F ≤ 1) : err R E F = 0 := by
  have h2 : (su fun v => er (nl (fun x y => R y x) F v) (rg R v)) = 0 := su_zero fun w => er_small (R := fun x y => R y x) hF h' w
  unfold err
  rw [su_zero fun w => er_small hE h w, h2]; rfl
theorem er_le (o : Ord J R) (hJ : ∀ w, J w < 3) {E : Fin n → Int} (hE : ∀ q, 0 ≤ E q) {M : Int} (hM : 0 ≤ M) (h : su E ≤ M) : (su fun w => er (nl R E w) (lf R w)) ≤ 7 * (M * M * M) := by
  have h1 : (su fun w => er (nl R E w) (lf R w)) ≤ su fun w => bi (decide (9 * 1 * (lf R w + 1) < 10 * M)) * (M * M) := by
    refine su_le fun w => ?_
    have n0 := nl_nonneg (R := R) hE w
    have n1 := nl_le (R := R) hE w
    unfold er
    by_cases r : lf R w < nl R E w
    · rw [bi_true (decide_eq_true r), bi_true (decide_eq_true (by have := lf_nonneg (R := R) w; omega : 9 * 1 * (lf R w + 1) < 10 * M))]
      have := Int.mul_le_mul (by omega : nl R E w ≤ M) (by omega : nl R E w ≤ M) n0 hM
      omega
    · rw [bi_false (decide_eq_false r), Int.zero_mul]
      exact Int.mul_nonneg (bi_nonneg _) (mul_self_nonneg M)
  rw [su_smul'] at h1
  have h2 := few_small o hJ (a := 1) hM
  have h3 := Int.mul_le_mul_of_nonneg_right (by omega : (su fun w => bi (decide (9 * 1 * (lf R w + 1) < 10 * M))) ≤ 7 * M) (mul_self_nonneg M)
  grind
theorem err_le (o : Ord J R) (hJ : ∀ w, J w < 3) {E F : Fin n → Int} (hE : ∀ q, 0 ≤ E q) (hF : ∀ q, 0 ≤ F q) {M : Int} (hM : 0 ≤ M) (h : su E ≤ M) (h' : su F ≤ M) : err R E F ≤ 14 * (M * M * M) := by
  have h1 := er_le o hJ hE hM h
  have h2 := er_le o.rev hJ hF hM h'
  have e4 : (su fun w => er (nl (fun x y => R y x) F w) (lf (fun x y => R y x) w)) = su fun v => er (nl (fun x y => R y x) F v) (rg R v) := rfl
  unfold err; omega
end
end BookCrossing.Stable
