import BookCrossing.Beyond.Compare
/-! The comparison of the two ends of an edge, averaged over a second edge. -/
namespace BookCrossing.Beyond
open BookCrossing.Every BookCrossing.Order

/-- the absolute value of the sum of signs at the ends of an edge -/
def mis (L : Nat) (e : Nat → Int) (s x y : Nat) : Nat := (ends L e s x y).natAbs
theorem mis_le {L : Nat} {e : Nat → Int} (he : ∀ x, e x = 1 ∨ e x = -1) (s x y : Nat) : mis L e s x y ≤ 2 * s := by
  have h1 := S_bd (n := L) (F := fun x' => (next s x x' : Int) * e x') (H := next s x) fun i _ => by rcases he i with h | h <;> rw [h] <;> omega
  have h2 := S_bd (n := L) (F := fun y' => (next s y' y : Int) * e y') (H := fun y' => next s y' y) fun i _ => by rcases he i with h | h <;> rw [h] <;> omega
  have h3 := next_right L s x
  have h4 := next_left L s y
  unfold mis ends
  omega
/-- shorter windows -/
theorem ends_short {L : Nat} {e : Nat → Int} (he : ∀ x, e x = 1 ∨ e x = -1) {s s' x y : Nat} (h : s' ≤ s) (hx : x + s < L) (hy : s ≤ y) (hy' : y < L) :
    -((2 * (s - s') : Nat) : Int) ≤ ends L e s x y - ends L e s' x y ∧ ends L e s x y - ends L e s' x y ≤ (2 * (s - s') : Nat) := by
  have key : ∀ (w w' : Nat → Nat), (∀ i, w' i ≤ w i) → sumN L w = s → sumN L w' = s' →
      -((s - s' : Nat) : Int) ≤ S L (fun i => (w i : Int) * e i) - S L (fun i => (w' i : Int) * e i) ∧ S L (fun i => (w i : Int) * e i) - S L (fun i => (w' i : Int) * e i) ≤ (s - s' : Nat) := by
    intro w w' h1 h2 h3
    have h4 : sumN L (fun i => w i - w' i) = s - s' := by
      have : sumN L (fun i => w i - w' i) + sumN L w' = sumN L w := by
        rw [← sumN_add]; exact sumN_congr fun i _ => by have := h1 i; omega
      omega
    rw [← h4, ← S_sub]
    refine S_bd fun i _ => ?_
    have := h1 i
    rcases he i with h | h <;> rw [h] <;> omega
  have h1 := key (next s x) (next s' x) (next_mono h x) (next_right_eq hx) (next_right_eq (by omega))
  have h2 := key (fun y' => next s y' y) (fun y' => next s' y' y) (fun y' => next_mono h y' y) (next_left_eq hy hy') (next_left_eq (by omega) hy')
  unfold ends
  omega

section
variable {L ρ : Nat} {R : Nat → Nat → Nat} {e : Nat → Int} (he : ∀ x, e x = 1 ∨ e x = -1) (hR : ∀ x y, R x y ≠ 0 → e x + e y = 0)
theorem devI_mono {s s' : Nat} (h : s' ≤ s) (x : Nat) : devI L ρ R s' x ≤ devI L ρ R s x := sumN_le fun _ _ => Nat.mul_le_mul_right _ (next_mono h _ _)
theorem devJ_mono {s s' : Nat} (h : s' ≤ s) (y : Nat) : devJ L ρ R s' y ≤ devJ L ρ R s y := sumN_le fun _ _ => Nat.mul_le_mul_right _ (next_mono h _ _)
include he hR
theorem compare_near {s s₁ x x₁ y : Nat} (y₁ : Nat) (h1 : x ≤ x₁) (h2 : x₁ ≤ x + s) (h3 : x + s ≤ x₁ + s₁) (hx : x + s < L) (hy : s ≤ y) (hy' : y < L) :
    ρ * mis L e s x y ≤ 2 * devI L ρ R s x + 2 * devJ L ρ R s y + 2 * kap L R x y + 2 * kap L R x₁ y₁ + 2 * (ρ * s₁) := by
  obtain ⟨s', rfl⟩ : ∃ s', x₁ = x + s' := ⟨x₁ - x, by omega⟩
  have a1 := compare_ends (ρ := ρ) he hR y₁ (show x + s' < L by omega) (show s' ≤ y by omega) hy'
  have a2 := ends_short he (show s' ≤ s by omega) hx hy hy'
  have a3 := devI_mono (L := L) (ρ := ρ) (R := R) (show s' ≤ s by omega) x
  have a4 := devJ_mono (L := L) (ρ := ρ) (R := R) (show s' ≤ s by omega) y
  have a5 : ρ * (s - s') ≤ ρ * s₁ := Nat.mul_le_mul_left ρ (by omega)
  have a6 : (ρ : Int) * (ends L e s x y - ends L e s' x y) ≤ 2 * (ρ * (s - s') : Nat) := by
    refine Int.le_trans (Int.mul_le_mul_of_nonneg_left a2.2 (by omega)) (Int.le_of_eq ?_)
    push_cast; grind
  have a7 : -(2 * (ρ * (s - s') : Nat) : Int) ≤ (ρ : Int) * (ends L e s x y - ends L e s' x y) := by
    refine Int.le_trans (Int.le_of_eq ?_) (Int.mul_le_mul_of_nonneg_left a2.1 (by omega))
    push_cast; grind
  rw [Int.mul_sub] at a6 a7
  have a8 : ((ρ * mis L e s x y : Nat) : Int) = (ρ * ends L e s x y).natAbs := by
    unfold mis; rw [Int.natAbs_mul]; simp
  omega
/-- the average over all edges that start in the last part of the window behind `x` -/
theorem average {s s₁ x y : Nat} (hs : s₁ ≤ s) (hx : x + s < L) (hy : s ≤ y) (hy' : y < L) (hd : ∀ x', sumN L (R x') ≤ 2 * ρ) :
    ρ * s₁ * (ρ * mis L e s x y) ≤ 2 * (ρ * s₁) * (2 * devI L ρ R s x + 2 * devJ L ρ R s y + 2 * kap L R x y + 2 * (ρ * s₁)) +
      2 * (N2 L fun x₁ y₁ => next s₁ (x + (s - s₁)) x₁ * (R x₁ y₁ * kap L R x₁ y₁)) + devI L ρ R s x * (ρ * (2 * s)) := by
  have w1 : ∀ x₁, next s₁ (x + (s - s₁)) x₁ ≤ next s x x₁ := fun x₁ => by
    unfold next
    by_cases c : x + (s - s₁) < x₁ ∧ x₁ ≤ x + (s - s₁) + s₁
    · rw [ite_eq_left c, ite_eq_left (by omega)]; exact Nat.le_refl _
    · rw [ite_eq_right c]; exact Nat.zero_le _
  -- the number of these edges
  have w2 : ρ * s₁ ≤ (sumN L fun x₁ => next s₁ (x + (s - s₁)) x₁ * sumN L (R x₁)) + devI L ρ R s x := by
    have h1 := next_right_eq (L := L) (s := s₁) (x := x + (s - s₁)) (by omega)
    unfold devI
    rw [← h1, ← sumN_mul, ← sumN_add]
    refine sumN_le fun x₁ _ => ?_
    have h2 := w1 x₁
    have h3 : ρ ≤ sumN L (R x₁) + ad (sumN L (R x₁)) ρ := by unfold ad; omega
    rcases bit_cases (next_le s₁ (x + (s - s₁)) x₁) with h | h
    · rw [h1, h]; simp
    · rw [h1, h, show next s x x₁ = 1 by have := next_le s x x₁; omega]; omega
  have w3 : (sumN L fun x₁ => next s₁ (x + (s - s₁)) x₁ * sumN L (R x₁)) ≤ 2 * (ρ * s₁) := by
    refine Nat.le_trans (sumN_le fun x₁ _ => Nat.mul_le_mul_left _ (hd x₁)) ?_
    rw [sumN_mul_right]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (next_right L s₁ _)) (Nat.le_of_eq (by grind))
  have w4 : (sumN L fun x₁ => next s₁ (x + (s - s₁)) x₁ * sumN L (R x₁)) = N2 L fun x₁ y₁ => next s₁ (x + (s - s₁)) x₁ * R x₁ y₁ := sumN_congr fun x₁ _ => (sumN_mul _ _ _).symm
  have w5 : (N2 L fun x₁ y₁ => next s₁ (x + (s - s₁)) x₁ * R x₁ y₁) * (ρ * mis L e s x y) ≤
      (N2 L fun x₁ y₁ => next s₁ (x + (s - s₁)) x₁ * R x₁ y₁) * (2 * devI L ρ R s x + 2 * devJ L ρ R s y + 2 * kap L R x y + 2 * (ρ * s₁)) + 2 * N2 L fun x₁ y₁ => next s₁ (x + (s - s₁)) x₁ * (R x₁ y₁ * kap L R x₁ y₁) := by
    rw [Nat.mul_comm, Nat.mul_comm (N2 L _) (_ + _ + _ + _), ← N2_mul, ← N2_mul, ← N2_mul, ← N2_add]
    refine N2_le fun x₁ y₁ _ _ => ?_
    unfold next
    by_cases c : x + (s - s₁) < x₁ ∧ x₁ ≤ x + (s - s₁) + s₁
    · rw [ite_eq_left c, Nat.one_mul, Nat.one_mul]
      have h := compare_near (ρ := ρ) (s₁ := s₁) he hR y₁ (show x ≤ x₁ by omega) (show x₁ ≤ x + s by omega) (by omega) hx hy hy'
      refine Nat.le_trans (Nat.mul_le_mul_right (R x₁ y₁) h) (Nat.le_of_eq (by grind))
    · rw [ite_eq_right c]; simp
  rw [← w4] at w5
  generalize (sumN L fun x₁ => next s₁ (x + (s - s₁)) x₁ * sumN L (R x₁)) = q at *
  have w6 : ρ * mis L e s x y ≤ ρ * (2 * s) := Nat.mul_le_mul_left ρ (mis_le he s x y)
  have w7 := Nat.mul_le_mul_right (ρ * mis L e s x y) w2
  have w8 := Nat.mul_le_mul_left (devI L ρ R s x) w6
  have w9 := Nat.mul_le_mul_right (2 * devI L ρ R s x + 2 * devJ L ρ R s y + 2 * kap L R x y + 2 * (ρ * s₁)) w3
  rw [Nat.add_mul] at w7
  omega
end
end BookCrossing.Beyond
