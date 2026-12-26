import BookCrossing.Stable.Swap
/-!
# Sums over pairs of vertices of both parts
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {n m : Nat}
/-- 1 for different indices -/
def ne (v w : Fin n) : Int := 1 - bi (decide (v = w))
theorem ne_same (v : Fin n) : ne v v = 0 := by unfold ne; rw [bi_true (decide_eq_true rfl)]; rfl
theorem ne_diff {v w : Fin n} (h : v ≠ w) : ne v w = 1 := by unfold ne; rw [bi_false (decide_eq_false h)]; rfl
theorem ne_comm (v w : Fin n) : ne v w = ne w v := by unfold ne; rw [bi_eq_comm]

/-- sum over two vertices of the second and two vertices of the first part -/
def Q4 (F : Fin n → Fin n → Fin m → Fin m → Int) : Int := su fun v => su fun w => su fun s => su fun t => F v w s t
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

/-- Pairs of indices with the same value. `x` is one of the three values. -/
theorem word_sum {a : Int} (hm : (m : Int) = 3 * a) (N : Fin m → Nat) (hN : ∀ s, N s < 3) {x : Nat} (hx : x < 3) :
    6 * (a * a) - 6 * a + 3 * ((gs N x - a) * (gs N x - a)) ≤ 2 * su fun s => su fun t => ne s t * bi (Nat.beq (N s) (N t)) := by
  have h1 : (su fun s => su fun t => ne s t * bi (Nat.beq (N s) (N t))) = gs N 0 * gs N 0 + gs N 1 * gs N 1 + gs N 2 * gs N 2 - m := by
    unfold gs
    rw [← su_mul, ← su_mul, ← su_mul, ← su_add, ← su_add]
    have h2 : ∀ s, (su fun t => ne s t * bi (Nat.beq (N s) (N t))) = (su fun t => bi (Nat.beq (N s) 0) * bi (Nat.beq (N t) 0)) + (su fun t => bi (Nat.beq (N s) 1) * bi (Nat.beq (N t) 1)) +
        (su fun t => bi (Nat.beq (N s) 2) * bi (Nat.beq (N t) 2)) - 1 := by
      intro s
      have h3 := su_eq s fun t => bi (Nat.beq (N s) (N t))
      rw [bi_true (Nat.beq_refl _)] at h3
      rw [← su_add, ← su_add]
      rw [show (su fun t => ne s t * bi (Nat.beq (N s) (N t))) = (su fun t => bi (Nat.beq (N s) (N t))) - su fun t => bi (decide (s = t)) * bi (Nat.beq (N s) (N t)) by
        rw [← su_sub]; exact su_congr fun t => by unfold ne; rw [Int.sub_mul, Int.one_mul], h3]
      refine congrArg (· - 1) (su_congr fun t => ?_)
      have g1 := hN s
      have g2 := hN t
      rcases (by omega : N s = 0 ∨ N s = 1 ∨ N s = 2) with e | e | e <;> rcases (by omega : N t = 0 ∨ N t = 1 ∨ N t = 2) with e' | e' | e' <;> rw [e, e'] <;> rfl
    rw [su_congr h2, su_sub, su_const, Int.one_mul]
  have h4 : gs N 0 + gs N 1 + gs N 2 = 3 * a := by
    unfold gs
    rw [← hm, ← su_add, ← su_add, su_congr fun s => three_groups (hN s), su_const, Int.one_mul]
  rw [h1, hm]
  have h5 : ∀ u v w : Int, u + v + w = 3 * a → 6 * (a * a) - 6 * a + 3 * ((u - a) * (u - a)) ≤ 2 * (u * u + v * v + w * w - 3 * a) := by
    intro u v w h
    have h6 := mul_self_nonneg (v - w)
    have h7 : u = 3 * a - v - w := by omega
    subst h7
    grind
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl
  · exact h5 _ _ _ h4
  · have := h5 (gs N 1) (gs N 0) (gs N 2) (by omega); omega
  · have := h5 (gs N 2) (gs N 0) (gs N 1) (by omega); omega
end
end BookCrossing.Stable
