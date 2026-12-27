import BookCrossing.Ratio.Table
import BookCrossing.Square.Sizes
/-!
# Numbers for the comparison of the sizes
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

/-- the difference of two quadratic functions with the same maximum -/
theorem quad_num {a b k l q : Int} (ha : 0 < a) (h1 : 2 * (a * q) ≤ b) (h2 : b ≤ 2 * (a * q) + 2 * a) :
    -(8 * a) ≤ 4 * (a * (k * k + l * l)) - 4 * ((k + l) * b) + 8 * (q * b) - 8 * (a * (q * q)) ∧
    (2 * (a * k) - b) * (2 * (a * k) - b) + (2 * (a * l) - b) * (2 * (a * l) - b) ≤ a * (4 * (a * (k * k + l * l)) - 4 * ((k + l) * b) + 8 * (q * b) - 8 * (a * (q * q))) + 8 * (a * a) := by
  have e : (2 * (a * k) - b) * (2 * (a * k) - b) + (2 * (a * l) - b) * (2 * (a * l) - b) = a * (4 * (a * (k * k + l * l)) - 4 * ((k + l) * b) + 8 * (q * b) - 8 * (a * (q * q))) + 2 * ((b - 2 * (a * q)) * (b - 2 * (a * q))) := by grind
  have m := Int.mul_le_mul (by omega : b - 2 * (a * q) ≤ 2 * a) (by omega : b - 2 * (a * q) ≤ 2 * a) (by omega) (by omega)
  have e2 : 2 * a * (2 * a) = 4 * (a * a) := by grind
  rw [e2] at m
  refine ⟨?_, by omega⟩
  have q1 := mul_self_nonneg (2 * (a * k) - b)
  have q2 := mul_self_nonneg (2 * (a * l) - b)
  refine Int.le_of_mul_le_mul_left (a := a) ?_ ha
  have e3 : a * -(8 * a) = -(8 * (a * a)) := by grind
  rw [e3]
  omega
/-- the square of the number of special edges is close to its best value -/
theorem near_sq {a b M k0 δ : Int} (ha : 1 ≤ a) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (δb : δ ≤ b) (hb : 2 * a ≤ b) (hY : 10 * b ≤ 37 * (a * a)) (h1 : 2 * (a * M) ≤ b + δ) (h3 : b ≤ 2 * (a * k0) + 2 * a) : M * M ≤ k0 * k0 + 3 * δ + 4 * a := by
  have Y0 := Int.mul_pos (by omega : 0 < a) (by omega : 0 < a)
  refine Int.le_of_mul_le_mul_left (a := a * a) ?_ Y0
  have aM := Int.mul_nonneg (by omega : 0 ≤ a) hM
  have q1 := Int.mul_le_mul (by omega : b - 2 * a ≤ 2 * (a * k0)) (by omega : b - 2 * a ≤ 2 * (a * k0)) (by omega) (by omega)
  have q2 := Int.mul_le_mul h1 h1 (by omega) (by omega)
  have q3 := Int.mul_le_mul_of_nonneg_right δb hδ
  have q4 := Int.mul_le_mul_of_nonneg_right hY hδ
  have q5 := Int.mul_le_mul_of_nonneg_right hY (by omega : 0 ≤ a)
  have q6 := Int.mul_nonneg (by omega : 0 ≤ a * a) hδ
  have e1 : 2 * (a * k0) * (2 * (a * k0)) = 4 * (a * a * (k0 * k0)) := by grind
  have e2 : (b - 2 * a) * (b - 2 * a) = b * b - 4 * (b * a) + 4 * (a * a) := by grind
  have e3 : 2 * (a * M) * (2 * (a * M)) = 4 * (a * a * (M * M)) := by grind
  have e4 : (b + δ) * (b + δ) = b * b + 2 * (b * δ) + δ * δ := by grind
  have e5 : 37 * (a * a) * δ = 37 * (a * a * δ) := Int.mul_assoc _ _ _
  have e6 : 37 * (a * a) * a = 37 * (a * a * a) := Int.mul_assoc _ _ _
  have e7 : a * a * (k0 * k0 + 3 * δ + 4 * a) = a * a * (k0 * k0) + 3 * (a * a * δ) + 4 * (a * a * a) := by grind
  have e8 : 10 * b * δ = 10 * (b * δ) := Int.mul_assoc _ _ _
  have e9 : 10 * b * a = 10 * (b * a) := Int.mul_assoc _ _ _
  have q7 := Int.mul_nonneg (by omega : 0 ≤ a * a) (by omega : 0 ≤ a)
  rw [e1, e2] at q1
  rw [e3, e4] at q2
  rw [e5, e8] at q4
  rw [e6, e9] at q5
  rw [e7]
  omega
/-- the integer part of `b / x` -/
theorem part_num {x b : Int} (hx : 1 ≤ x) (hb : 0 ≤ b) : ∃ δ : Int, 0 ≤ δ ∧ x * δ ≤ b ∧ ∀ y : Int, x * y ≤ b → y ≤ δ := by
  have e1 := Int.mul_ediv_add_emod b x
  have e2 := Int.emod_nonneg b (by omega : x ≠ 0)
  have e3 := Int.emod_lt_of_pos b (by omega : 0 < x)
  refine ⟨b / x, Int.ediv_nonneg hb (by omega), by omega, fun y hy => Int.not_lt.1 fun g => ?_⟩
  have := Int.mul_le_mul_of_nonneg_left (by omega : b / x + 1 ≤ y) (by omega : 0 ≤ x)
  rw [Int.mul_add, Int.mul_one] at this; omega
/-- the surplus is small against `a b` -/
theorem surplus_small {x a b S : Int} (hx : 1000 ≤ x) (ha : 1 ≤ a) (hb : 1 ≤ b) (hY : 10 * b ≤ 37 * (a * a)) (hS : 0 ≤ S) (h : x * x * (a * S) ≤ b * b) : 5 * (x * S) < a * b := by
  have ab := Int.mul_pos (by omega : 0 < a) (by omega : 0 < b)
  have s1 : x * x * S ≤ 4 * (a * b) := by
    refine Int.le_of_mul_le_mul_left (a := a) ?_ (by omega)
    have := Int.mul_le_mul_of_nonneg_right hY (by omega : 0 ≤ b)
    have e1 : a * (x * x * S) = x * x * (a * S) := Int.mul_left_comm _ _ _
    have e2 : a * (4 * (a * b)) = 4 * (a * a * b) := by grind
    have e3 : 37 * (a * a) * b = 37 * (a * a * b) := Int.mul_assoc _ _ _
    have e4 : 10 * b * b = 10 * (b * b) := Int.mul_assoc _ _ _
    have aab := Int.mul_nonneg (mul_self_nonneg a) (by omega : 0 ≤ b)
    rw [e3, e4] at this
    rw [e1, e2]; omega
  rcases (by omega : S = 0 ∨ 1 ≤ S) with g | g
  · rw [g]; omega
  · have q1 := Int.mul_pos (by omega : 0 < x) (by omega : 0 < S)
    have q2 := Int.mul_le_mul_of_nonneg_right hx (Int.le_of_lt q1)
    rw [Int.mul_assoc] at s1; omega
/-- the larger one of the two numbers of special edges, where `H` is 0 if the sizes of the groups are different at both corners -/
theorem max_spec {a b δ k l C H : Int} {K K' e e' : Nat} (hK : (K : Int) = k) (hK' : (K' : Int) = l) (h1 : 2 * (a * k) ≤ b + δ) (h2 : 2 * (a * l) ≤ b + δ) (kb : 100 * (k * k) ≤ C * b) (lb : 100 * (l * l) ≤ C * b)
    (hH : H = 1 ∨ (H = 0 ∧ 1 ≤ e ∧ 1 ≤ e')) : ∃ W : Int, 0 ≤ W ∧ 2 * (a * W) ≤ b + δ ∧ k * k + l * l - k * l ≤ W * W ∧ 4 * ((max (bonus e K) (bonus e' K') : Nat) : Int) ≤ W * W + H * (W * W) ∧ 100 * (W * W) ≤ C * b := by
  have k0 : ∀ (e K W : Nat), K ≤ W → (H = 1 ∨ (H = 0 ∧ 1 ≤ e)) → 4 * (bonus e K : Int) ≤ (W : Int) * W + H * ((W : Int) * W) := fun e K W h r => by
    have g := Int.ofNat_le.2 (Nat.mul_le_mul h h)
    push_cast at g
    rcases r with rfl | ⟨rfl, r⟩
    · have := Int.ofNat_le.2 (bonus_half e K)
      push_cast at this; omega
    · have := Nat.mul_le_mul (Nat.sub_le K e) (Nat.sub_le K e)
      have := Int.ofNat_le.2 (by rw [bonus_pos r]; omega : 4 * bonus e K ≤ K * K)
      push_cast at this; omega
  have hm : max (bonus e K) (bonus e' K') = bonus e K ∨ max (bonus e K) (bonus e' K') = bonus e' K' := by omega
  subst hK hK'
  rcases Nat.le_total K' K with g | g
  · have j := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.2 g) (Int.natCast_nonneg K')
    refine ⟨K, by omega, h1, by omega, ?_, kb⟩
    rcases hm with r | r <;> rw [r]
    · exact k0 _ _ _ (Nat.le_refl _) (by omega)
    · exact k0 _ _ _ g (by omega)
  · have j := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.2 g) (Int.natCast_nonneg K)
    refine ⟨K', by omega, h2, by omega, ?_, lb⟩
    rcases hm with r | r <;> rw [r]
    · exact k0 _ _ _ g (by omega)
    · exact k0 _ _ _ (Nat.le_refl _) (by omega)
end BookCrossing.Stable
