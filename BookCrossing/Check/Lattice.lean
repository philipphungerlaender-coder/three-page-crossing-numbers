/-!
Integer points at which a sum of squares of affine forms is small.

A positive definite quadratic polynomial is written as a sum of terms `g (h x + ∑ a_j x_j + b) ^ 2`, one for every variable `x`, in which the variables `x_j` belong to the preceding terms.
`visit` runs through all integer points at which such a sum is at most `B` and tests a property at each of them.
-/
namespace BookCrossing.Lattice

/-- a term: weight, coefficient of the new variable, coefficients of the variables that are already fixed (the last one first), constant -/
structure Row where
  g : Nat
  h : Nat
  a : List Int
  b : Int

def dot : List Int → List Int → Int
  | a :: A, v :: V => a * v + dot A V
  | _, _ => 0
/-- the affine form at the point `x`, if the variables `vs` are fixed -/
def Row.val (r : Row) (vs : List Int) (x : Int) : Int := r.h * x + (dot r.a vs + r.b)
/-- the sum of squares at the point `xs` -/
def sq : List Row → List Int → List Int → Int
  | r :: rows, vs, x :: xs => r.g * (r.val vs x * r.val vs x) + sq rows (x :: vs) xs
  | _, _, _ => 0
/-- all variables, the last one first -/
def fin : List Int → List Int → List Int
  | vs, [] => vs
  | vs, x :: xs => fin (x :: vs) xs

/-- an upper bound for the square root -/
def root (n : Nat) : Nat := 2 ^ (Nat.log2 n / 2 + 1)
theorem lt_root {z n : Nat} (h : z * z ≤ n) : z < root n := by
  apply Classical.byContradiction; intro hc
  have h1 : root n ≤ z := Nat.le_of_not_lt hc
  have h2 := Nat.le_trans (Nat.mul_le_mul h1 h1) h
  have h3 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have h4 : root n * root n = 2 ^ (2 * (Nat.log2 n / 2 + 1)) := by
    unfold root; rw [← Nat.pow_add]; congr 1; omega
  have h5 : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ (2 * (Nat.log2 n / 2 + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- a test for `k` consecutive integers -/
def allFrom (p : Int → Bool) : Nat → Int → Bool
  | 0, _ => true
  | k + 1, x => p x && allFrom p k (x + 1)
theorem allFrom_sound {p : Int → Bool} : ∀ (k : Nat) (y : Int), allFrom p k y = true → ∀ x, y ≤ x → x < y + k → p x = true
  | 0, y, _, x, h1, h2 => by omega
  | k + 1, y, h, x, h1, h2 => by
    simp only [allFrom, Bool.and_eq_true] at h
    rcases (show x = y ∨ y + 1 ≤ x by omega) with e | e
    · rw [e]; exact h.1
    · exact allFrom_sound k (y + 1) h.2 x e (by omega)

/-- all integer points with sum at most `B` -/
def visit (leaf : List Int → Bool) : List Row → List Int → Int → Bool
  | [], vs, _ => leaf vs
  | r :: rows, vs, B =>
    allFrom (fun x => bif decide ((r.g : Int) * (r.val vs x * r.val vs x) ≤ B) then visit leaf rows (x :: vs) (B - r.g * (r.val vs x * r.val vs x)) else true)
      (2 * root (B.toNat / r.g) / r.h + 2) ((-(root (B.toNat / r.g) : Int) - (dot r.a vs + r.b)) / r.h)

theorem sq_nonneg : ∀ (rows : List Row) (vs xs : List Int), 0 ≤ sq rows vs xs
  | [], _, _ => Int.le_refl _
  | _ :: _, _, [] => Int.le_refl _
  | r :: rows, vs, x :: xs => by
    have h1 := sq_nonneg rows (x :: vs) xs
    have h2 : 0 ≤ r.val vs x * r.val vs x := by
      rcases Int.le_total 0 (r.val vs x) with h | h
      · exact Int.mul_nonneg h h
      · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
    have h3 := Int.mul_nonneg (Int.natCast_nonneg r.g) h2
    simp only [sq]; omega

theorem visit_sound (leaf : List Int → Bool) : ∀ (rows : List Row) (vs : List Int) (B : Int), (∀ r, r ∈ rows → 0 < r.g ∧ 0 < r.h) → visit leaf rows vs B = true →
    ∀ xs : List Int, xs.length = rows.length → sq rows vs xs ≤ B → leaf (fin vs xs) = true
  | [], vs, B, _, h, xs, hl, _ => by
    cases xs with
    | nil => exact h
    | cons x xs => simp at hl
  | r :: rows, vs, B, hr, h, xs, hl, hs => by
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      obtain ⟨hg, hh⟩ := hr r (by simp)
      have n0 := sq_nonneg rows (x :: vs) xs
      simp only [sq] at hs
      obtain ⟨L, hL⟩ : ∃ L, L = r.val vs x := ⟨_, rfl⟩
      rw [← hL] at hs
      -- the form is small
      have a1 : L.natAbs * L.natAbs ≤ B.toNat / r.g := by
        rw [Nat.le_div_iff_mul_le hg]
        have e : ((L.natAbs * L.natAbs * r.g : Nat) : Int) = r.g * (L * L) := by
          rw [Int.natCast_mul, Int.natCast_mul, Int.natAbs_mul_self' L, Int.mul_comm]
        omega
      have a2 := lt_root a1
      obtain ⟨S, hS⟩ : ∃ S, S = root (B.toNat / r.g) := ⟨_, rfl⟩
      obtain ⟨c, hc⟩ : ∃ c, c = dot r.a vs + r.b := ⟨_, rfl⟩
      have a3 : L = r.h * x + c := by rw [hL, hc]; rfl
      rw [← hS] at a2
      simp only [visit] at h
      rw [← hS, ← hc] at h
      have hp : (0 : Int) < r.h := by omega
      have b1 : (-(S : Int) - c) / r.h ≤ x := by
        apply Int.ediv_le_of_le_mul hp
        rw [Int.mul_comm]; omega
      have b2 : x < (-(S : Int) - c) / r.h + ((2 * S / r.h + 2 : Nat) : Int) := by
        have c1 := Int.emod_add_mul_ediv (-(S : Int) - c) r.h
        have c2 := Int.emod_lt_of_pos (-(S : Int) - c) hp
        have c3 := Nat.div_add_mod (2 * S) r.h
        have c4 := Nat.mod_lt (2 * S) hh
        generalize (-(S : Int) - c) / r.h = q at *
        generalize 2 * S / r.h = q' at *
        apply Classical.byContradiction; intro hcon
        have d1 : q + (q' + 2) ≤ x := by omega
        have d2 := Int.mul_le_mul_of_nonneg_left d1 (Int.le_of_lt hp)
        have d3 : (r.h : Int) * (q + (q' + 2)) = r.h * q + ((r.h * q' : Nat) : Int) + 2 * r.h := by rw [Int.natCast_mul]; grind
        omega
      have key := allFrom_sound _ _ h x b1 b2
      have le : (r.g : Int) * (r.val vs x * r.val vs x) ≤ B := by rw [← hL]; omega
      rw [decide_eq_true le, Bool.cond_true] at key
      exact visit_sound leaf rows (x :: vs) _ (fun r' h' => hr r' (by simp [h'])) key xs (by simpa using hl) (by rw [← hL]; omega)
end BookCrossing.Lattice
