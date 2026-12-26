import BookCrossing.Check.Lattice
import BookCrossing.Check.Blocks
/-! The least number of crossings of a drawing of `K_{5,n}` with the six types of `K5/Upper.lean`, for every `n`. -/
namespace BookCrossing.K5
open BookCrossing BookCrossing.Lattice
open BookCrossing.Blocks (tri tri_two)

/-- number of crossings of a drawing with `x0, ..., x5` vertices of the types 1|02211, 1|02111, 1|02110, 1|02100, 3|22012, 3|20012 -/
def val (x0 x1 x2 x3 x4 x5 : Nat) : Nat := 2 * tri x0 + 3 * tri x1 + 2 * tri x2 + 3 * tri x3 + 3 * tri x4 + 2 * tri x5 + x0 * x1 + x1 * x2 + x2 * x3 + x0 * x4 + x4 * x5

/-- `228 val - 71 n² + 248 n` as a polynomial -/
def R (x0 x1 x2 x3 x4 x5 : Int) : Int :=
  114 * (2 * (x0 * x0) + 3 * (x1 * x1) + 2 * (x2 * x2) + 3 * (x3 * x3) + 3 * (x4 * x4) + 2 * (x5 * x5) + 2 * (x0 * x1 + x1 * x2 + x2 * x3 + x0 * x4 + x4 * x5))
    - 114 * (2 * x0 + 3 * x1 + 2 * x2 + 3 * x3 + 3 * x4 + 2 * x5)
    - 71 * ((x0 + x1 + x2 + x3 + x4 + x5) * (x0 + x1 + x2 + x3 + x4 + x5)) + 248 * (x0 + x1 + x2 + x3 + x4 + x5)

theorem val_R (x0 x1 x2 x3 x4 x5 : Nat) : 228 * (val x0 x1 x2 x3 x4 x5 : Int) =
    71 * (((x0 + x1 + x2 + x3 + x4 + x5 : Nat) : Int) * ((x0 + x1 + x2 + x3 + x4 + x5 : Nat) : Int)) - 248 * ((x0 + x1 + x2 + x3 + x4 + x5 : Nat) : Int) + R x0 x1 x2 x3 x4 x5 := by
  have t : ∀ k : Nat, (k : Int) * k = 2 * (tri k : Int) + k := fun k => by have := tri_two k; rw [← Int.natCast_mul]; omega
  unfold val R
  simp only [Int.natCast_add, Int.natCast_mul]
  rw [t x0, t x1, t x2, t x3, t x4, t x5]
  simp only [Int.cast_ofNat_Int]
  grind

/-- 114 further vertices, distributed as in the optimal solution, do not change `R` -/
theorem R_shift (x0 x1 x2 x3 x4 x5 k : Int) : R (x0 + 33 * k) (x1 + 4 * k) (x2 + 26 * k) (x3 + 15 * k) (x4 + k) (x5 + 35 * k) = R x0 x1 x2 x3 x4 x5 := by
  unfold R; grind

def rows : List Row := [⟨128269, 1, [-15], 5⟩, ⟨5966, 30, [-71, 15], 20⟩, ⟨1924035, 4, [0, -1, -1], -1⟩, ⟨570, 172, [86, -142, 15, -71], 20⟩, ⟨860, 157, [-71, 43, -71, -71, 43], 10⟩]
/-- `R + 58` is a sum of five squares -/
theorem R_sq (x0 x1 x2 x3 x4 x5 : Int) : sq rows [x4] [x3, x5, x1, x2, x0] = 135020 * (R x0 x1 x2 x3 x4 x5 + 58) := by
  simp only [rows, sq, Row.val, dot, R]; grind

def leaf : List Int → Bool
  | [x0, x2, x1, x5, x3, x4] => bif decide (-28 ≤ R x0 x1 x2 x3 x4 x5) then decide (R x0 x1 x2 x3 x4 x5 ≠ -16) else false
  | _ => false
theorem visit_ok : visit leaf rows [0] (135020 * 42) = true := by decide +kernel

theorem R_ge (x0 x1 x2 x3 x4 x5 : Int) : -28 ≤ R x0 x1 x2 x3 x4 x5 ∧ R x0 x1 x2 x3 x4 x5 ≠ -16 := by
  have e : R x0 x1 x2 x3 x4 x5 = R (x0 - 33 * x4) (x1 - 4 * x4) (x2 - 26 * x4) (x3 - 15 * x4) 0 (x5 - 35 * x4) := by
    rw [← R_shift (x0 - 33 * x4) (x1 - 4 * x4) (x2 - 26 * x4) (x3 - 15 * x4) 0 (x5 - 35 * x4) x4]
    congr 1 <;> omega
  rw [e]
  generalize x0 - 33 * x4 = y0; generalize x1 - 4 * x4 = y1; generalize x2 - 26 * x4 = y2; generalize x3 - 15 * x4 = y3; generalize x5 - 35 * x4 = y5
  rcases Int.lt_or_le (-16) (R y0 y1 y2 y3 0 y5) with h | h
  · omega
  · have h1 := visit_sound leaf rows [0] (135020 * 42) (by decide) visit_ok [y3, y5, y1, y2, y0] rfl (by rw [R_sq]; omega)
    simp only [fin, leaf] at h1
    by_cases c : -28 ≤ R y0 y1 y2 y3 0 y5
    · rw [decide_eq_true c, Bool.cond_true] at h1
      exact ⟨c, of_decide_eq_true h1⟩
    · rw [decide_eq_false c] at h1; exact absurd h1 (by simp)

/-! ### The value for every `n` -/
/-- `(71 n² - 248 n - 28) / 228` rounded up, and one more if `n` leaves the remainder 2 or 32 modulo 114 -/
def formula (n : Nat) : Int := (71 * ((n * n : Nat) : Int) - 248 * n - 28 + 227) / 228 + (if n % 114 = 2 ∨ n % 114 = 32 then 1 else 0)

/-- `71 n² - 248 n` is congruent to 16 modulo 228 if `n ≡ 2` or `n ≡ 32` modulo 114 -/
theorem congr16 {n : Nat} (h : n % 114 = 2 ∨ n % 114 = 32) : ∃ q : Int, 71 * ((n : Int) * n) - 248 * n = 228 * q + 16 := by
  obtain ⟨k, hk⟩ : ∃ k : Nat, k = n / 114 := ⟨_, rfl⟩
  have e : n = 114 * k + n % 114 := by omega
  rcases h with h | h <;> rw [h] at e
  · exact ⟨71 * 57 * (k * k) + (142 - 124) * k - 1, by rw [e]; simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int]; grind⟩
  · exact ⟨71 * 57 * (k * k) + (71 * 32 - 124) * k + 284, by rw [e]; simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int]; grind⟩

/-- Every drawing with these types has at least `formula n` crossings. -/
theorem formula_le (x0 x1 x2 x3 x4 x5 : Nat) : formula (x0 + x1 + x2 + x3 + x4 + x5) ≤ (val x0 x1 x2 x3 x4 x5 : Int) := by
  have h1 := val_R x0 x1 x2 x3 x4 x5
  obtain ⟨h2, h3⟩ := R_ge x0 x1 x2 x3 x4 x5
  generalize R x0 x1 x2 x3 x4 x5 = r at *
  generalize val x0 x1 x2 x3 x4 x5 = v at *
  generalize x0 + x1 + x2 + x3 + x4 + x5 = n at *
  have e : ((n * n : Nat) : Int) = (n : Int) * n := Int.natCast_mul n n
  unfold formula
  split
  · next c =>
    obtain ⟨q, hq⟩ := congr16 c
    rw [← e] at hq h1
    generalize n * n = N at *
    omega
  · rw [← e] at h1
    generalize n * n = N at *
    omega

/-- numbers of vertices of the six types for `n = 0, ..., 113` -/
def wit : List (List Nat) := [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 1, 0], [0, 1, 0, 1, 1, 0], [0, 1, 0, 1, 1, 1], [1, 0, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 2],
  [2, 0, 2, 1, 1, 2], [2, 1, 2, 1, 1, 2], [2, 1, 2, 1, 1, 3], [2, 1, 2, 2, 1, 3], [3, 1, 2, 2, 1, 3], [3, 1, 3, 2, 1, 3], [3, 1, 3, 2, 1, 4], [4, 1, 3, 2, 1, 4],
  [4, 1, 4, 2, 1, 4], [4, 1, 4, 2, 1, 5], [5, 1, 4, 2, 1, 5], [5, 1, 4, 3, 1, 5], [5, 1, 4, 3, 1, 6], [6, 1, 4, 3, 1, 6], [6, 1, 5, 3, 1, 6], [6, 1, 5, 3, 1, 7],
  [7, 1, 5, 3, 1, 7], [7, 1, 6, 3, 1, 7], [7, 1, 6, 3, 1, 8], [7, 1, 6, 4, 1, 8], [8, 1, 6, 4, 1, 8], [8, 1, 7, 4, 1, 8], [8, 1, 7, 4, 1, 9], [9, 1, 7, 4, 1, 9],
  [9, 1, 8, 4, 1, 9], [9, 1, 8, 4, 1, 10], [9, 2, 7, 5, 1, 10], [10, 1, 8, 5, 1, 10], [10, 2, 8, 5, 1, 10], [10, 2, 8, 5, 1, 11], [11, 1, 9, 5, 1, 11], [11, 2, 9, 5, 1, 11],
  [11, 2, 9, 5, 1, 12], [11, 2, 9, 6, 1, 12], [12, 2, 9, 6, 1, 12], [12, 2, 9, 6, 1, 13], [12, 2, 10, 6, 1, 13], [13, 2, 10, 6, 1, 13], [13, 2, 10, 6, 1, 14], [13, 2, 11, 6, 1, 14],
  [14, 2, 11, 6, 1, 14], [14, 2, 11, 6, 1, 15], [14, 2, 11, 7, 1, 15], [15, 2, 11, 7, 1, 15], [15, 2, 12, 7, 1, 15], [15, 2, 12, 7, 1, 16], [16, 2, 12, 7, 1, 16], [16, 2, 13, 7, 1, 16],
  [16, 2, 13, 7, 1, 17], [16, 2, 13, 8, 1, 17], [17, 2, 13, 8, 1, 17], [17, 2, 13, 8, 1, 18], [17, 2, 14, 8, 1, 18], [18, 2, 14, 8, 1, 18], [18, 2, 14, 8, 1, 19], [18, 2, 15, 8, 1, 19],
  [18, 3, 14, 9, 1, 19], [18, 3, 14, 9, 1, 20], [19, 2, 15, 9, 1, 20], [19, 3, 15, 9, 1, 20], [19, 3, 15, 9, 1, 21], [20, 2, 16, 9, 1, 21], [20, 3, 16, 9, 1, 21], [20, 3, 16, 9, 1, 22],
  [20, 3, 16, 10, 1, 22], [21, 3, 16, 10, 1, 22], [21, 3, 17, 10, 1, 22], [21, 3, 17, 10, 1, 23], [22, 3, 17, 10, 1, 23], [22, 3, 18, 10, 1, 23], [22, 3, 18, 10, 1, 24], [23, 3, 18, 10, 1, 24],
  [23, 3, 18, 11, 1, 24], [23, 3, 18, 11, 1, 25], [24, 3, 18, 11, 1, 25], [24, 3, 19, 11, 1, 25], [24, 3, 19, 11, 1, 26], [25, 3, 19, 11, 1, 26], [25, 3, 20, 11, 1, 26], [24, 4, 19, 12, 2, 26],
  [25, 3, 20, 12, 1, 27], [26, 3, 20, 12, 1, 27], [25, 4, 20, 12, 2, 27], [26, 3, 21, 12, 1, 28], [27, 3, 21, 12, 1, 28], [26, 4, 21, 12, 2, 28], [26, 4, 21, 13, 2, 28], [27, 4, 21, 13, 1, 29],
  [27, 4, 21, 13, 2, 29], [27, 4, 22, 13, 2, 29], [28, 4, 22, 13, 1, 30], [28, 4, 22, 13, 2, 30], [28, 4, 23, 13, 2, 30], [29, 4, 23, 13, 1, 31], [29, 4, 23, 14, 1, 31], [29, 4, 23, 14, 2, 31],
  [30, 4, 23, 14, 1, 32], [30, 4, 24, 14, 1, 32], [30, 4, 24, 14, 2, 32], [31, 4, 24, 14, 1, 33], [31, 4, 25, 14, 1, 33], [31, 4, 25, 14, 2, 33], [31, 4, 25, 15, 2, 33], [32, 4, 25, 15, 1, 34],
  [32, 4, 25, 15, 2, 34], [32, 4, 26, 15, 2, 34]]
/-- the multiplicities for `n` vertices -/
def mu (n i : Nat) : Nat := ((wit.getD (n % 114) []).getD i 0) + [33, 4, 26, 15, 1, 35].getD i 0 * (n / 114)
def okw (r : Nat) : Bool :=
  let x := fun i => ((wit.getD r []).getD i 0)
  Nat.beq (x 0 + x 1 + x 2 + x 3 + x 4 + x 5) r && (bif Nat.beq r 2 || Nat.beq r 32 then decide (R (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 212)
    else decide (-28 ≤ R (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) && decide (R (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ≤ 199))
theorem okw_all : ∀ r, r < 114 → okw r = true := by decide +kernel

/-- an entry of the table -/
def wt (n i : Nat) : Nat := (wit.getD (n % 114) []).getD i 0
theorem mu_eq (n : Nat) : mu n 0 = wt n 0 + 33 * (n / 114) ∧ mu n 1 = wt n 1 + 4 * (n / 114) ∧ mu n 2 = wt n 2 + 26 * (n / 114) ∧ mu n 3 = wt n 3 + 15 * (n / 114) ∧
    mu n 4 = wt n 4 + 1 * (n / 114) ∧ mu n 5 = wt n 5 + 35 * (n / 114) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem okw_wt (n : Nat) : Nat.beq (wt n 0 + wt n 1 + wt n 2 + wt n 3 + wt n 4 + wt n 5) (n % 114) = true ∧
    (bif Nat.beq (n % 114) 2 || Nat.beq (n % 114) 32 then decide (R (wt n 0) (wt n 1) (wt n 2) (wt n 3) (wt n 4) (wt n 5) = 212)
      else decide (-28 ≤ R (wt n 0) (wt n 1) (wt n 2) (wt n 3) (wt n 4) (wt n 5)) && decide (R (wt n 0) (wt n 1) (wt n 2) (wt n 3) (wt n 4) (wt n 5) ≤ 199)) = true := by
  have h := okw_all (n % 114) (Nat.mod_lt _ (by decide))
  rw [okw, Bool.and_eq_true] at h
  exact h

theorem mu_sum (n : Nat) : mu n 0 + mu n 1 + mu n 2 + mu n 3 + mu n 4 + mu n 5 = n := by
  have h1 := Nat.eq_of_beq_eq_true (okw_wt n).1
  have h2 := mu_eq n
  omega
/-- The bound is attained for all `n`. -/
theorem val_mu (n : Nat) : (val (mu n 0) (mu n 1) (mu n 2) (mu n 3) (mu n 4) (mu n 5) : Int) ≤ formula n := by
  have h2 := (okw_wt n).2
  have h1 := val_R (mu n 0) (mu n 1) (mu n 2) (mu n 3) (mu n 4) (mu n 5)
  rw [mu_sum] at h1
  have e2 : R (mu n 0) (mu n 1) (mu n 2) (mu n 3) (mu n 4) (mu n 5) = R (wt n 0) (wt n 1) (wt n 2) (wt n 3) (wt n 4) (wt n 5) := by
    rw [← R_shift (wt n 0) (wt n 1) (wt n 2) (wt n 3) (wt n 4) (wt n 5) ((n / 114 : Nat) : Int)]
    obtain ⟨a0, a1, a2, a3, a4, a5⟩ := mu_eq n
    congr 1 <;> omega
  rw [e2] at h1
  clear e2
  generalize R (wt n 0) (wt n 1) (wt n 2) (wt n 3) (wt n 4) (wt n 5) = r at h1 h2
  generalize val (mu n 0) (mu n 1) (mu n 2) (mu n 3) (mu n 4) (mu n 5) = v at *
  have e : ((n * n : Nat) : Int) = (n : Int) * n := Int.natCast_mul n n
  rw [← e] at h1
  unfold formula
  by_cases c : n % 114 = 2 ∨ n % 114 = 32
  · have c' : (Nat.beq (n % 114) 2 || Nat.beq (n % 114) 32) = true := by rcases c with c | c <;> rw [c] <;> rfl
    rw [c', Bool.cond_true] at h2
    have h3 := of_decide_eq_true h2
    rw [ite_eq_left c]
    generalize n * n = N at *
    omega
  · have c' : (Nat.beq (n % 114) 2 || Nat.beq (n % 114) 32) = false := by
      rw [Bool.or_eq_false_iff]
      constructor
      · exact Bool.eq_false_iff.mpr fun h => c (Or.inl (Nat.eq_of_beq_eq_true h))
      · exact Bool.eq_false_iff.mpr fun h => c (Or.inr (Nat.eq_of_beq_eq_true h))
    rw [c', Bool.cond_false, Bool.and_eq_true] at h2
    have h3 := of_decide_eq_true h2.1
    have h4 := of_decide_eq_true h2.2
    rw [ite_eq_right c]
    generalize n * n = N at *
    omega
end BookCrossing.K5
