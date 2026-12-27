import BookCrossing.Flag.Main
/-!
# Indicators, and sums over the vertices of one or two parts
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- `x` if `b` holds, otherwise 0 -/
def wh (b : Bool) (x : Int) : Int := bif b then x else 0
/-- 1 if `b` holds, otherwise 0 -/
def bi (b : Bool) : Int := wh b 1
theorem wh_bi (p : Bool) (x : Int) : wh p x = x * bi p := by
  cases p
  · exact (Int.mul_zero x).symm
  · exact (Int.mul_one x).symm
theorem bi_and (p q : Bool) : bi (p && q) = bi p * bi q := by cases p <;> cases q <;> rfl
theorem bi_sq (p : Bool) : bi p * bi p = bi p := by cases p <;> rfl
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

/-! ## Sums over one part -/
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
/-- one summand -/
theorem su_ge {F : Fin n → Int} (h : ∀ i, 0 ≤ F i) (i : Fin n) : F i ≤ su F := by
  rw [← su_eq i F]
  refine su_le fun j => ?_
  have := Int.mul_le_mul_of_nonneg_right (bi_01 (decide (i = j))).2 (h j)
  omega
theorem su_ge2 {F : Fin n → Fin m → Int} (h : ∀ i j, 0 ≤ F i j) (i : Fin n) (j : Fin m) : F i j ≤ su fun i => su fun j => F i j :=
  Int.le_trans (su_ge (h i) j) (su_ge (F := fun i => su fun j => F i j) (fun i => su_nonneg (h i)) i)
theorem su_exists {n : Nat} {P : Fin n → Bool} (h : 1 ≤ su fun w => bi (P w)) : ∃ w, P w = true := by
  by_cases g : ∃ w, P w = true
  · exact g
  · rw [su_zero fun w => bi_false (Bool.eq_false_iff.2 fun e => g ⟨w, e⟩)] at h; omega
theorem ex_su {n : Nat} {P : Fin n → Bool} {w : Fin n} (h : P w = true) : 1 ≤ su fun w => bi (P w) := by
  have := su_ge (F := fun w => bi (P w)) (fun _ => bi_nonneg _) w
  rwa [bi_true h] at this
theorem sum_and (P : Fin n → Bool) (Q : Fin m → Bool) : (su fun w => su fun t => bi (P w && Q t)) = (su fun w => bi (P w)) * su fun t => bi (Q t) := by
  rw [← su_mul]; exact su_congr fun w => su_congr fun t => bi_and _ _
theorem sum_fst (F : Fin n → Int) : (su fun w => su fun _ : Fin m => F w) = m * su F := by
  rw [su_congr fun w => su_const (F w), su_smul', Int.mul_comm]
theorem sum_snd (F : Fin m → Int) : (su fun _ : Fin n => su fun t => F t) = n * su F := by
  rw [su_const, Int.mul_comm]
end

/-! ## Sums over two vertices of each part -/
section
variable {n m : Nat}
/-- 1 for different indices -/
def ne (v w : Fin n) : Int := 1 - bi (decide (v = w))
theorem ne_same (v : Fin n) : ne v v = 0 := by unfold ne; rw [bi_true (decide_eq_true rfl)]; rfl
theorem ne_diff {v w : Fin n} (h : v ≠ w) : ne v w = 1 := by unfold ne; rw [bi_false (decide_eq_false h)]; rfl
theorem ne_comm (v w : Fin n) : ne v w = ne w v := by unfold ne; rw [bi_eq_comm]
/-- sum over two vertices of the second and two vertices of the first part -/
def Q4 (F : Fin n → Fin n → Fin m → Fin m → Int) : Int := su fun v => su fun w => su fun s => su fun t => F v w s t
theorem q4_nonneg {F : Fin n → Fin n → Fin m → Fin m → Bool} : 0 ≤ Q4 fun v w s t => bi (F v w s t) := su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
variable (F G : Fin n → Fin n → Fin m → Fin m → Int)
theorem q4_add : Q4 (fun v w s t => F v w s t + G v w s t) = Q4 F + Q4 G := by
  unfold Q4; simp only [← su_add]
theorem q4_sub : Q4 (fun v w s t => F v w s t - G v w s t) = Q4 F - Q4 G := by
  unfold Q4; simp only [← su_sub]
theorem q4_smul (c : Int) : Q4 (fun v w s t => c * F v w s t) = c * Q4 F := by
  unfold Q4; simp only [← su_smul]
theorem q4_b : Q4 (fun v w s t => F w v s t) = Q4 F := su_comm fun v w => su fun s => su fun t => F w v s t
theorem q4_a : Q4 (fun v w s t => F v w t s) = Q4 F := su_congr fun v => su_congr fun w => su_comm fun s t => F v w t s
/-- first the pair `v, s`, then the pair `w, t` -/
theorem q4_mid : Q4 F = su fun v => su fun s => su fun w => su fun t => F v w s t := su_congr fun v => su_comm fun w s => su fun t => F v w s t
theorem q4_mul (A : Fin n → Fin n → Int) (B : Fin m → Fin m → Int) : Q4 (fun v w s t => A v w * B s t) = (su fun v => su fun w => A v w) * su fun s => su fun t => B s t := by
  unfold Q4
  simp only [su_smul, su_smul']
theorem q4_fst (A : Fin n → Fin n → Int) (B : Fin n → Fin n → Fin m → Fin m → Int) : Q4 (fun v w s t => A v w * B v w s t) = su fun v => su fun w => A v w * su fun s => su fun t => B v w s t := by
  unfold Q4
  simp only [su_smul]
theorem q4_out : Q4 F = su fun s => su fun t => su fun v => su fun w => F v w s t := by
  unfold Q4
  have h1 : ∀ v, (su fun w => su fun s => su fun t => F v w s t) = su fun s => su fun t => su fun w => F v w s t := by
    intro v
    rw [su_comm fun w s => su fun t => F v w s t]
    exact su_congr fun s => su_comm fun w t => F v w s t
  rw [su_congr h1, su_comm fun v s => su fun t => su fun w => F v w s t]
  exact su_congr fun s => su_comm fun v t => su fun w => F v w s t
theorem q4_snd (A : Fin m → Fin m → Int) (B : Fin n → Fin n → Fin m → Fin m → Int) : Q4 (fun v w s t => A s t * B v w s t) = su fun s => su fun t => A s t * su fun v => su fun w => B v w s t := by
  rw [q4_out]
  simp only [su_smul]
theorem q4_pair (A : Fin n → Fin m → Int) : Q4 (fun v w s t => A v s * A w t) = (su fun v => su fun s => A v s) * su fun v => su fun s => A v s := by
  rw [q4_mid]
  simp only [su_smul, su_smul']
end
end BookCrossing.Stable
