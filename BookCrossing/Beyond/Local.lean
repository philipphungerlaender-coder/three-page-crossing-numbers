import BookCrossing.Beyond.Base
/-! Two vertices of different kinds with a small distance: their edges on one page cannot be arranged without a loss. -/
namespace BookCrossing.Beyond
open BookCrossing.Every BookCrossing.Order

/-- a product of two sums -/
theorem prod_sums (p q : Nat → Nat) : ∀ n, sumN n p * sumN n q = sumN n fun y => p y * sumN y q + q y * sumN y p + p y * q y
  | 0 => rfl
  | n + 1 => by simp only [sumN]; rw [← prod_sums p q n]; grind
/-- the loss at the position `x` -/
def loss (L ρ : Nat) (G : Nat → Nat → Nat) (x : Nat) : Nat := (sumN L fun y => G x y * gapE L ρ G x y) + (gam ρ ρ - gam ρ (degree L G x))

section
variable {L S : Nat} {J : Nat → Nat} {G : Nat → Nat → Nat} (hG : Clean L S J G) {β : Nat → Nat} (hβ : ∀ x, β x ≤ 1) (hc : ∀ x y, G x y = 1 → β x ≠ β y)
include hG
theorem lk_shift {x x' : Nat} (h : x ≤ x') (y : Nat) : lk L G x y ≤ lk L G x' y + (x' - x) := by
  have h1 := count_interval L (x + 1) (x' - x)
  refine Nat.le_trans ?_ (Nat.add_le_add_left h1 _)
  unfold lk after
  rw [← sumN_add]
  refine sumN_le fun z _ => ?_
  have := hG.le z y
  by_cases c : x < z
  · by_cases c' : x' < z
    · rw [ite_eq_left c, ite_eq_left c']; omega
    · rw [ite_eq_left c, ite_eq_right c', ite_eq_left (by omega)]; omega
  · rw [ite_eq_right c]; exact Nat.zero_le _
omit hG in
theorem lk_mono {x x' : Nat} (h : x ≤ x') (y : Nat) : lk L G x' y ≤ lk L G x y := by
  unfold lk after
  refine sumN_le fun z _ => ?_
  by_cases c : x' < z
  · rw [ite_eq_left c, ite_eq_left (by omega)]; exact Nat.le_refl _
  · rw [ite_eq_right c]; exact Nat.zero_le _
omit hG in
/-- the edges at `x` that lose nothing -/
def tight (L t : Nat) (G : Nat → Nat → Nat) (x y : Nat) : Nat := if G x y = 1 ∧ rk G x y < 2 * t ∧ 5 * t ≤ lk L G x y then 1 else 0
/-- Either there is a loss at `x`, or there are enough edges at `x` that lose nothing. -/
theorem loss_or (t x : Nat) : t * t * t ≤ loss L (8 * t) G x ∨ t ≤ sumN L (tight L t G x) := by
  rcases Nat.lt_or_ge (degree L G x) (2 * t) with h | h
  · refine Or.inl (Nat.le_trans ?_ (Nat.le_add_left _ _))
    have h1 := gam_missing (8 * t) (degree L G x)
    have h2 : 6 * t ≤ 8 * t - degree L G x := by omega
    have h3 := Nat.mul_le_mul (Nat.mul_le_mul h2 h2) h2
    have h4 : 6 * t * (6 * t) * (6 * t) = 216 * (t * t * t) := by grind
    omega
  · by_cases h0 : t * t * t ≤ loss L (8 * t) G x
    · exact Or.inl h0
    refine Or.inr ?_
    have h1 := rank_sum (hG.le x) (fun r => if r < 2 * t then 1 else 0) L
    rw [count_lt] at h1
    have h2 : t * t * (sumN L fun y => G x y * if rk G x y < 2 * t then 1 else 0) ≤ t * t * sumN L (tight L t G x) + sumN L fun y => G x y * gapE L (8 * t) G x y := by
      rw [← sumN_mul, ← sumN_mul, ← sumN_add]
      refine sumN_le fun y _ => ?_
      unfold tight gapE
      rcases bit_cases (hG.le x y) with c | c
      · rw [c]; simp
      · rw [c, Nat.one_mul, Nat.one_mul]
        by_cases c1 : rk G x y < 2 * t
        · by_cases c2 : 5 * t ≤ lk L G x y
          · rw [ite_eq_left c1, ite_eq_left ⟨rfl, c1, c2⟩]; omega
          · have h3 : t ≤ 8 * t - (rk G x y + lk L G x y) := by omega
            have := Nat.mul_le_mul h3 h3
            rw [ite_eq_left c1]; omega
        · rw [ite_eq_right c1]; omega
    have h3 : (sumN L fun y => G x y * if rk G x y < 2 * t then 1 else 0) = 2 * t := by
      refine Eq.trans h1 ?_
      show min (degree L G x) (2 * t) = _
      omega
    have h4 : (sumN L fun y => G x y * gapE L (8 * t) G x y) ≤ loss L (8 * t) G x := Nat.le_add_right _ _
    rw [h3] at h2
    have h5 : t * t * (2 * t) = 2 * (t * t * t) := by grind
    have h6 : t * t * t < t * t * sumN L (tight L t G x) := by omega
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left h6)
include hβ hc
/-- **Two close vertices of different kinds.** -/
theorem close_pair {t x x' : Nat} (h1 : x < x') (h2 : x' ≤ x + t) (h3 : x / S = x' / S) (h4 : J x = J x') (h5 : β x ≠ β x') :
    t * t * t ≤ loss L (8 * t) G x + loss L (8 * t) G x' + (sumN L fun y => G x y * hole L S J G x' y) + sumN L fun y => G x' y * hole L S J G x y := by
  rcases loss_or hG t x with a1 | a1
  · omega
  rcases loss_or hG t x' with a2 | a2
  · omega
  -- no common neighbours
  have h6 : ∀ y, G x y = 1 → G x' y = 1 → False := fun y b1 b2 => by
    have c1 := hc x y b1
    have c2 := hc x' y b2
    have c3 := hβ x
    have c4 := hβ x'
    have c5 := hβ y
    omega
  have r1 : ∀ z y, sumN y (tight L t G z) ≤ rk G z y := fun z y => sumN_le fun w _ => by
    unfold tight
    split
    · rename_i c; omega
    · exact Nat.zero_le _
  have b1 : ∀ y, tight L t G x y * (8 * t * sumN y (tight L t G x')) ≤ G x y * hole L S J G x' y := fun y => by
    by_cases c : G x y = 1 ∧ rk G x y < 2 * t ∧ 5 * t ≤ lk L G x y
    · have d1 := hG.piece x y c.1
      have d2 := hG.back c.1
      have d3 := lk_shift hG (Nat.le_of_lt h1) y
      have d4 : G x' y = 0 := by rcases bit_cases (hG.le x' y) with d | d; exact d; exact absurd d fun d => h6 y c.1 d
      unfold hole
      rw [show tight L t G x y = 1 from ite_eq_left c, c.1, ite_eq_left ⟨⟨by omega, by omega, by omega⟩, d4⟩]
      have d5 := Nat.mul_le_mul (r1 x' y) (show 4 * t ≤ lk L G x' y by omega)
      have d6 : 8 * t * sumN y (tight L t G x') = 2 * (sumN y (tight L t G x') * (4 * t)) := by grind
      omega
    · rw [show tight L t G x y = 0 from ite_eq_right c, Nat.zero_mul]; exact Nat.zero_le _
  have b2 : ∀ y, tight L t G x' y * (8 * t * sumN y (tight L t G x)) ≤ G x' y * hole L S J G x y := fun y => by
    by_cases c : G x' y = 1 ∧ rk G x' y < 2 * t ∧ 5 * t ≤ lk L G x' y
    · have d1 := hG.piece x' y c.1
      have d2 := hG.back c.1
      have d3 := lk_mono (L := L) (G := G) (Nat.le_of_lt h1) y
      have d4 : G x y = 0 := by rcases bit_cases (hG.le x y) with d | d; exact d; exact absurd d fun d => h6 y d c.1
      unfold hole
      rw [show tight L t G x' y = 1 from ite_eq_left c, c.1, ite_eq_left ⟨⟨by omega, by omega, by omega⟩, d4⟩]
      have d5 := Nat.mul_le_mul (r1 x y) (show 4 * t ≤ lk L G x y by omega)
      have d6 : 8 * t * sumN y (tight L t G x) = 2 * (sumN y (tight L t G x) * (4 * t)) := by grind
      omega
    · rw [show tight L t G x' y = 0 from ite_eq_right c, Nat.zero_mul]; exact Nat.zero_le _
  have b3 := Nat.add_le_add (sumN_le (n := L) fun y _ => b1 y) (sumN_le (n := L) fun y _ => b2 y)
  have b4 := prod_sums (tight L t G x) (tight L t G x') L
  have b5 : (sumN L fun y => tight L t G x y * (8 * t * sumN y (tight L t G x'))) + (sumN L fun y => tight L t G x' y * (8 * t * sumN y (tight L t G x))) = 8 * t * (sumN L (tight L t G x) * sumN L (tight L t G x')) := by
    rw [b4, ← sumN_mul, ← sumN_add]
    refine sumN_congr fun y _ => ?_
    have : tight L t G x y * tight L t G x' y = 0 := by
      unfold tight
      by_cases c : G x y = 1 ∧ rk G x y < 2 * t ∧ 5 * t ≤ lk L G x y
      · rw [ite_eq_right (c := G x' y = 1 ∧ _) fun c' => h6 y c.1 c'.1, Nat.mul_zero]
      · rw [ite_eq_right c, Nat.zero_mul]
    rw [this]; grind
  have b6 := Nat.mul_le_mul_left (8 * t) (Nat.mul_le_mul a1 a2)
  have b7 : 8 * t * (t * t) = 8 * (t * t * t) := by grind
  omega
end
end BookCrossing.Beyond
