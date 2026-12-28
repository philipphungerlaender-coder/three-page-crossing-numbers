import BookCrossing.Beyond.Local
import BookCrossing.Beyond.Switch
/-! Two improvements of the lower bound for one page: for vertices with too few edges and for close vertices of different kinds. -/
namespace BookCrossing.Beyond
open BookCrossing.Every BookCrossing.Order

/-- close vertices of different kinds in the same piece -/
def closeP (S t : Nat) (β : Nat → Nat) (x x' : Nat) : Nat := if x < x' ∧ x' ≤ x + t ∧ x / S = x' / S ∧ β x ≠ β x' then 1 else 0
/-- `1` for a position `x'` with `x < x' ≤ x + t` -/
def next (t x x' : Nat) : Nat := if x < x' ∧ x' ≤ x + t then 1 else 0
theorem next_right (L t x : Nat) : sumN L (next t x) ≤ t := by
  refine Nat.le_trans (Nat.le_of_eq (sumN_congr fun x' _ => ?_)) (count_interval L (x + 1) t)
  unfold next
  by_cases c : x < x' ∧ x' ≤ x + t
  · rw [ite_eq_left c, ite_eq_left (by omega)]
  · rw [ite_eq_right c, ite_eq_right (by omega)]
theorem next_left (L t x' : Nat) : (sumN L fun x => next t x x') ≤ t := by
  refine Nat.le_trans (sumN_le fun x _ => ?_) (count_interval L (x' - t) t)
  unfold next
  by_cases c : x < x' ∧ x' ≤ x + t
  · rw [ite_eq_left c, ite_eq_left (by omega)]; exact Nat.le_refl _
  · rw [ite_eq_right c]; exact Nat.zero_le _

section
variable {L S : Nat} {J : Nat → Nat} {G : Nat → Nat → Nat} (hG : Clean L S J G)
include hG
theorem total_loss (ρ : Nat) : ρ * ρ * N2 L G + sumN L (loss L ρ G) + N2 L (hole L S J G) + (sumN L fun z => gam ρ ρ - gam ρ (degree L G z)) ≤ 4 * X G L + 2 * (L * gam ρ ρ) := by
  have h1 := base hG ρ
  have h2 : (N2 L fun x y => G x y * (ρ * ρ + gapE L ρ G x y)) = ρ * ρ * N2 L G + sumN L fun x => sumN L fun y => G x y * gapE L ρ G x y := by
    rw [← N2_mul]
    show _ = _ + N2 L _
    rw [← N2_add]
    exact N2_congr fun x y _ _ => by rw [Nat.mul_add, Nat.mul_comm (G x y)]
  have h3 : sumN L (loss L ρ G) = (sumN L fun x => sumN L fun y => G x y * gapE L ρ G x y) + sumN L fun z => gam ρ ρ - gam ρ (degree L G z) := sumN_add _ _ _
  have h4 : (sumN L fun z => gam ρ (degree L G z)) + (sumN L fun z => gam ρ ρ - gam ρ (degree L G z)) = L * gam ρ ρ := by
    rw [← sumN_add, ← sumN_const]
    exact sumN_congr fun z _ => by have := gam_le ρ (degree L G z); omega
  omega
/-- **The gain for vertices with fewer than `ρ` edges.** -/
theorem deficit_gain (ρ : Nat) : 3 * (ρ * ρ) * N2 L G + 2 * (sumN L fun z => (ρ - degree L G z) * (ρ - degree L G z) * (ρ - degree L G z)) ≤ 12 * X G L + 6 * (L * gam ρ ρ) := by
  have h1 := total_loss hG ρ
  have h2 : (sumN L fun z => gam ρ ρ - gam ρ (degree L G z)) ≤ sumN L (loss L ρ G) := sumN_le fun z _ => Nat.le_add_left _ _
  have h3 : (sumN L fun z => (ρ - degree L G z) * (ρ - degree L G z) * (ρ - degree L G z)) ≤ 3 * sumN L fun z => gam ρ ρ - gam ρ (degree L G z) := by
    rw [← sumN_mul]
    exact sumN_le fun z _ => by have := gam_missing ρ (degree L G z); omega
  have h4 : 3 * (ρ * ρ) * N2 L G = 3 * (ρ * ρ * N2 L G) := Nat.mul_assoc _ _ _
  omega
/-- **The gain for close vertices of different kinds.** -/
theorem local_gain {β : Nat → Nat} (hβ : ∀ x, β x ≤ 1) (hc : ∀ x y, G x y = 1 → β x ≠ β y) {t : Nat} (ht : 0 < t) :
    2 * (8 * t * (8 * t)) * N2 L G + t * t * N2 L (closeP S t β) ≤ 8 * X G L + 4 * (L * gam (8 * t) (8 * t)) + t * t * N2 L (switch L S (8 * t) t J G) := by
  have h1 := total_loss hG (8 * t)
  have key : ∀ x x', t * t * t * closeP S t β x x' ≤ t * t * t * switch L S (8 * t) t J G x x' + (next t x x' * loss L (8 * t) G x + next t x x' * loss L (8 * t) G x' +
      next t x x' * (sumN L fun y => G x y * hole L S J G x' y) + next t x x' * sumN L fun y => G x' y * hole L S J G x y) := by
    intro x x'
    unfold closeP
    by_cases c : x < x' ∧ x' ≤ x + t ∧ x / S = x' / S ∧ β x ≠ β x'
    · have e : next t x x' = 1 := ite_eq_left ⟨c.1, c.2.1⟩
      rw [ite_eq_left c, e]
      have low : ∀ z, ¬ 8 * t ≤ 2 * degree L G z → t * t * t ≤ loss L (8 * t) G z := fun z hz => by
        have a1 := gam_missing (8 * t) (degree L G z)
        have a2 : 4 * t ≤ 8 * t - degree L G z := by omega
        have a3 := Nat.mul_le_mul (Nat.mul_le_mul a2 a2) a2
        have a4 : 4 * t * (4 * t) * (4 * t) = 64 * (t * t * t) := by grind
        have a5 : gam (8 * t) (8 * t) - gam (8 * t) (degree L G z) ≤ loss L (8 * t) G z := Nat.le_add_left _ _
        omega
      by_cases c1 : J x = J x'
      · have := close_pair hG hβ hc c.1 c.2.1 c.2.2.1 c1 c.2.2.2
        omega
      · by_cases c2 : 8 * t ≤ 2 * degree L G x
        · by_cases c3 : 8 * t ≤ 2 * degree L G x'
          · rw [show switch L S (8 * t) t J G x x' = 1 from ite_eq_left ⟨c.1, c.2.1, c.2.2.1, c1, c2, c3⟩]; omega
          · have := low x' c3; omega
        · have := low x c2; omega
    · rw [ite_eq_right c, Nat.mul_zero]; exact Nat.zero_le _
  have h2 := N2_le (L := L) fun x x' _ _ => key x x'
  rw [N2_add, N2_add, N2_add, N2_add, N2_mul, N2_mul] at h2
  have a1 : (N2 L fun x x' => next t x x' * loss L (8 * t) G x) ≤ t * sumN L (loss L (8 * t) G) := by
    rw [← sumN_mul]
    refine sumN_le fun x _ => ?_
    rw [sumN_mul_right]
    exact Nat.mul_le_mul_right _ (next_right L t x)
  have a2 : (N2 L fun x x' => next t x x' * loss L (8 * t) G x') ≤ t * sumN L (loss L (8 * t) G) := by
    rw [N2_comm, ← sumN_mul]
    refine sumN_le fun x' _ => ?_
    rw [sumN_mul_right]
    exact Nat.mul_le_mul_right _ (next_left L t x')
  have a3 : (N2 L fun x x' => next t x x' * sumN L fun y => G x y * hole L S J G x' y) ≤ t * N2 L (hole L S J G) := by
    rw [N2_comm]
    unfold N2
    rw [← sumN_mul]
    refine sumN_le fun x' _ => ?_
    refine Nat.le_trans (sumN_le fun x _ => Nat.mul_le_mul_left _ (sumN_le (G := fun y => hole L S J G x' y) fun y _ => Nat.le_trans (Nat.mul_le_mul_right _ (hG.le x y)) (Nat.le_of_eq (Nat.one_mul _)))) ?_
    rw [sumN_mul_right]
    exact Nat.mul_le_mul_right _ (next_left L t x')
  have a4 : (N2 L fun x x' => next t x x' * sumN L fun y => G x' y * hole L S J G x y) ≤ t * N2 L (hole L S J G) := by
    unfold N2
    rw [← sumN_mul]
    refine sumN_le fun x _ => ?_
    refine Nat.le_trans (sumN_le fun x' _ => Nat.mul_le_mul_left _ (sumN_le (G := fun y => hole L S J G x y) fun y _ => Nat.le_trans (Nat.mul_le_mul_right _ (hG.le x' y)) (Nat.le_of_eq (Nat.one_mul _)))) ?_
    rw [sumN_mul_right]
    exact Nat.mul_le_mul_right _ (next_right L t x)
  have h3 : t * (t * t * N2 L (closeP S t β)) ≤ t * (t * t * N2 L (switch L S (8 * t) t J G) + 2 * (sumN L (loss L (8 * t) G) + N2 L (hole L S J G))) := by
    have e1 : t * (t * t * N2 L (closeP S t β)) = t * t * t * N2 L (closeP S t β) := by grind
    have e2 : t * (t * t * N2 L (switch L S (8 * t) t J G) + 2 * (sumN L (loss L (8 * t) G) + N2 L (hole L S J G))) =
      t * t * t * N2 L (switch L S (8 * t) t J G) + (t * sumN L (loss L (8 * t) G) + t * sumN L (loss L (8 * t) G) + t * N2 L (hole L S J G) + t * N2 L (hole L S J G)) := by grind
    rw [e1, e2]
    refine Nat.le_trans h2 (Nat.add_le_add_left ?_ _)
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a1 a2) a3) a4
  have h4 := Nat.le_of_mul_le_mul_left h3 ht
  have e3 : 2 * (8 * t * (8 * t)) * N2 L G = 2 * (8 * t * (8 * t) * N2 L G) := Nat.mul_assoc _ _ _
  omega
end
end BookCrossing.Beyond
