import BookCrossing.Stable.Local
/-!
# Sums over all vertices of one part
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem wh_bi (p : Bool) (x : Int) : wh p x = x * bi p := by
  cases p
  · exact (Int.mul_zero x).symm
  · exact (Int.mul_one x).symm
theorem bi_and (p q : Bool) : bi (p && q) = bi p * bi q := by cases p <;> cases q <;> rfl
theorem bi_sq (p : Bool) : bi p * bi p = bi p := by cases p <;> rfl
theorem bi_not (p : Bool) : bi (!p) = 1 - bi p := by cases p <;> rfl
theorem bi_01 (p : Bool) : 0 ≤ bi p ∧ bi p ≤ 1 := by cases p <;> decide
theorem bi_nonneg (p : Bool) : 0 ≤ bi p := (bi_01 p).1
theorem bi_true {p : Bool} (h : p = true) : bi p = 1 := by rw [h]; rfl
theorem bi_false {p : Bool} (h : p = false) : bi p = 0 := by rw [h]; rfl
/-- an inequality only has to hold where the indicator is 1 -/
theorem bi_mul_le {p : Bool} {x y : Int} (h : p = true → x ≤ y) : bi p * x ≤ bi p * y := by
  cases p
  · rw [bi_false rfl, Int.zero_mul, Int.zero_mul]; exact Int.le_refl 0
  · rw [bi_true rfl, Int.one_mul, Int.one_mul]; exact h rfl
theorem bi_mul_congr {p : Bool} {x y : Int} (h : p = true → x = y) : bi p * x = bi p * y := by
  cases p
  · rw [bi_false rfl, Int.zero_mul, Int.zero_mul]
  · rw [h rfl]
theorem bi_mul_nonneg {p : Bool} {x : Int} (h : p = true → 0 ≤ x) : 0 ≤ bi p * x := by
  have := bi_mul_le h; rwa [Int.mul_zero] at this
theorem bi_le {p q : Bool} (h : p = true → q = true) : bi p ≤ bi q := by
  cases p
  · exact bi_nonneg q
  · rw [h rfl]; exact Int.le_refl _

/-- sum over all indices -/
def su {n : Nat} (F : Fin n → Int) : Int := lsum F (List.finRange n)
section
variable {n m : Nat}
theorem su_congr {F G : Fin n → Int} (h : ∀ i, F i = G i) : su F = su G := lsum_ext h _
theorem su_add (F G : Fin n → Int) : su (fun i => F i + G i) = su F + su G := lsum_add F G _
theorem su_smul (c : Int) (F : Fin n → Int) : su (fun i => c * F i) = c * su F := lsum_smul c F _
theorem su_smul' (c : Int) (F : Fin n → Int) : su (fun i => F i * c) = su F * c := lsum_smul_right c F _
theorem su_sub (F G : Fin n → Int) : su (fun i => F i - G i) = su F - su G := by
  have h1 := su_add F fun i => (-1) * G i
  rw [su_smul] at h1
  rw [su_congr (fun i => show F i - G i = F i + (-1) * G i by omega), h1]; omega
theorem su_const (c : Int) : su (fun _ : Fin n => c) = c * n := by
  unfold su; rw [lsum_const, List.length_finRange]
theorem su_zero {F : Fin n → Int} (h : ∀ i, F i = 0) : su F = 0 := by
  rw [su_congr h, su_const, Int.zero_mul]
theorem su_le {F G : Fin n → Int} (h : ∀ i, F i ≤ G i) : su F ≤ su G := lsum_mono fun i _ => h i
theorem su_nonneg {F : Fin n → Int} (h : ∀ i, 0 ≤ F i) : 0 ≤ su F := lsum_nonneg h _
theorem su_comm (F : Fin n → Fin m → Int) : (su fun i => su fun j => F i j) = su fun j => su fun i => F i j := lsum_comm F _ _
theorem su_mul (F : Fin n → Int) (G : Fin m → Int) : (su fun i => su fun j => F i * G j) = su F * su G := by
  rw [su_congr fun i => su_smul (F i) G, su_smul']
/-- only the index `i` counts -/
theorem su_eq (i : Fin n) (F : Fin n → Int) : (su fun j => bi (decide (i = j)) * F j) = F i := by
  have h : ∀ j, bi (decide (i = j)) * F j = if i = j then F i else 0 := by
    intro j
    by_cases e : i = j
    · rw [ite_eq_left e, e, bi_true (decide_eq_true rfl), Int.one_mul]
    · rw [ite_eq_right e, bi_false (decide_eq_false e), Int.zero_mul]
  rw [su_congr h]; exact lsum_fin i _
theorem su_eq1 (i : Fin n) : (su fun j => bi (decide (i = j))) = 1 := by
  rw [← su_eq i fun _ => 1]
  exact su_congr fun j => (Int.mul_one _).symm
theorem bi_eq_comm (i j : Fin n) : bi (decide (i = j)) = bi (decide (j = i)) := by
  by_cases e : i = j
  · rw [e]
  · rw [bi_false (decide_eq_false e), bi_false (decide_eq_false fun h => e h.symm)]
end

/-- the order of the sums over pairs -/
theorem su_swap4 {n m : Nat} (F : Fin n → Fin n → Fin m → Fin m → Int) :
    (su fun v => su fun w => su fun s => su fun t => F v w s t) = su fun v => su fun s => su fun w => su fun t => F v w s t :=
  su_congr fun v => su_comm fun w s => su fun t => F v w s t
end BookCrossing.Stable
