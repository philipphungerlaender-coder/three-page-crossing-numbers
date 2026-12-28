import BookCrossing.Beyond.Average
/-! The kinds of the vertices at the two ends of the edges on one page. -/
namespace BookCrossing.Beyond
open BookCrossing.Every BookCrossing.Order

/-- the edges between two pieces -/
def rect (S : Nat) (G : Nat → Nat → Nat) (i j x y : Nat) : Nat := if x / S = i ∧ y / S = j then G x y else 0
theorem rect_le (S : Nat) (G : Nat → Nat → Nat) (i j x y : Nat) : rect S G i j x y ≤ G x y := by unfold rect; split; exact Nat.le_refl _; exact Nat.zero_le _
/-- the windows behind `x` and before `y` stay in the pieces of `x` and `y` -/
def Inside (L S s x y : Nat) : Prop := x + s < L ∧ (x + s) / S = x / S ∧ s ≤ y ∧ (y - s) / S = y / S
instance (L S s x y : Nat) : Decidable (Inside L S s x y) := by unfold Inside; infer_instance
/-- the edges with this property -/
def ins (L S s : Nat) (G : Nat → Nat → Nat) (x y : Nat) : Nat := if Inside L S s x y then G x y else 0
/-- the sum of the deviations of the numbers of edges from `ρ` -/
def dev (L ρ : Nat) (G : Nat → Nat → Nat) : Nat := sumN L fun z => ad (degree L G z) ρ
theorem div_between {S a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) (h : a / S = c / S) : b / S = a / S := by
  have h3 := Nat.div_le_div_right (c := S) h1
  have h4 := Nat.div_le_div_right (c := S) h2
  omega

section
variable {L S ρ : Nat} {J : Nat → Nat} {G : Nat → Nat → Nat} (hG : Clean L S J G)
theorem ins_le (s x y : Nat) : ins L S s G x y ≤ G x y := by unfold ins; split; exact Nat.le_refl _; exact Nat.zero_le _
include hG
theorem deg_eq (x j : Nat) : deg L S G x j = if J x = j then degree L G x else 0 := by
  by_cases h : J x = j
  · rw [ite_eq_left h, ← h, deg_main hG]
  · rw [ite_eq_right h]
    refine (sumN_congr fun y _ => ?_).trans (sumN_zero L)
    by_cases c : y / S = j
    · rw [ite_eq_left c]
      rcases bit_cases (hG.le x y) with h1 | h1
      · exact h1
      · exact absurd ((hG.piece x y h1).1.symm.trans c) h
    · exact ite_eq_right c
theorem row_rect {i j x : Nat} (h : x / S = i) : sumN L (rect S G i j x) = if J x = j then degree L G x else 0 := by
  rw [← deg_eq hG]
  refine sumN_congr fun y _ => ?_
  unfold rect
  by_cases c : y / S = j
  · rw [ite_eq_left ⟨h, c⟩, ite_eq_left c]
  · rw [ite_eq_right c, ite_eq_right fun h' => c h'.2]
theorem col_rect {i j y : Nat} (h : y / S = j) : col L (rect S G i j) y = if J y = i then degree L G y else 0 := by
  rw [← deg_eq hG]
  refine sumN_congr fun x _ => ?_
  unfold rect
  by_cases c : x / S = i
  · rw [ite_eq_left ⟨c, h⟩, ite_eq_left c, hG.symm x y]
  · rw [ite_eq_right c, ite_eq_right fun h' => c h'.1]
omit hG in
/-- one vertex `z` and one vertex `z'` of its window -/
theorem window_point (hd : ∀ x, degree L G x ≤ 2 * ρ) (z z' : Nat) : degree L G z * ad (if J z' = J z then degree L G z' else 0) ρ ≤
    2 * (degree L G z * ad (degree L G z') ρ) + ρ * ad (degree L G z) ρ + 2 * (ρ * ρ) * if J z ≠ J z' ∧ ρ ≤ 2 * degree L G z ∧ ρ ≤ 2 * degree L G z' then 1 else 0 := by
  by_cases c : J z' = J z
  · rw [ite_eq_left c]; omega
  · rw [ite_eq_right c, show ad 0 ρ = ρ by unfold ad; omega]
    by_cases c1 : ρ ≤ 2 * degree L G z'
    · by_cases c2 : ρ ≤ 2 * degree L G z
      · rw [ite_eq_left ⟨Ne.symm c, c2, c1⟩]
        have := Nat.mul_le_mul_right ρ (hd z)
        rw [Nat.mul_assoc 2] at this
        omega
      · have h1 : degree L G z ≤ ad (degree L G z) ρ := by unfold ad; omega
        have := Nat.mul_le_mul_right ρ h1
        rw [Nat.mul_comm ρ (ad _ _)]
        omega
    · have h1 : ρ ≤ 2 * ad (degree L G z') ρ := by unfold ad; omega
      have := Nat.mul_le_mul_left (degree L G z) h1
      rw [show degree L G z * (2 * ad (degree L G z') ρ) = 2 * (degree L G z * ad (degree L G z') ρ) by grind] at this
      omega
omit hG in
/-- the sum over all windows, for both directions -/
theorem window_total (hd : ∀ x, degree L G x ≤ 2 * ρ) {s : Nat} (w : Nat → Nat → Nat) (q : Nat → Nat → Nat) (h1 : ∀ z, sumN L (w z) ≤ s) (h2 : ∀ z', (sumN L fun z => w z z') ≤ s)
    (h3 : ∀ z z', w z z' * (if J z ≠ J z' ∧ ρ ≤ 2 * degree L G z ∧ ρ ≤ 2 * degree L G z' then 1 else 0) ≤ q z z') :
    (N2 L fun z z' => w z z' * (degree L G z * ad (if J z' = J z then degree L G z' else 0) ρ)) ≤ 5 * (ρ * s) * dev L ρ G + 2 * (ρ * ρ) * N2 L q := by
  have a1 : (N2 L fun z z' => w z z' * (degree L G z * ad (if J z' = J z then degree L G z' else 0) ρ)) ≤
      (N2 L fun z z' => 2 * (w z z' * (degree L G z * ad (degree L G z') ρ))) + (N2 L fun z z' => ρ * (w z z' * ad (degree L G z) ρ)) + N2 L fun z z' => 2 * (ρ * ρ) * q z z' := by
    rw [← N2_add, ← N2_add]
    refine N2_le fun z z' _ _ => ?_
    have b1 := Nat.mul_le_mul_left (w z z') (window_point (L := L) (G := G) (J := J) hd z z')
    have b2 := Nat.mul_le_mul_left (2 * (ρ * ρ)) (h3 z z')
    grind
  have a2 : (N2 L fun z z' => w z z' * (degree L G z * ad (degree L G z') ρ)) ≤ 2 * (ρ * s) * dev L ρ G := by
    rw [N2_comm]
    unfold N2 dev
    rw [← sumN_mul]
    refine sumN_le fun z' _ => ?_
    refine Nat.le_trans (sumN_le (G := fun z => w z z' * (2 * ρ * ad (degree L G z') ρ)) fun z _ => Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hd z))) ?_
    rw [sumN_mul_right]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (h2 z')) (Nat.le_of_eq (by grind))
  have a3 : (N2 L fun z z' => w z z' * ad (degree L G z) ρ) ≤ s * dev L ρ G := by
    unfold N2 dev
    rw [← sumN_mul]
    refine sumN_le fun z _ => ?_
    rw [sumN_mul_right]
    exact Nat.mul_le_mul_right _ (h1 z)
  rw [N2_mul, N2_mul, N2_mul] at a1
  have a4 := Nat.mul_le_mul_left ρ a3
  have e1 : 5 * (ρ * s) * dev L ρ G = 2 * (2 * (ρ * s) * dev L ρ G) + ρ * (s * dev L ρ G) := by grind
  omega
/-- the windows behind the first end -/
theorem devI_total (hd : ∀ x, degree L G x ≤ 2 * ρ) (s : Nat) : (N2 L fun x y => ins L S s G x y * devI L ρ (rect S G (x / S) (y / S)) s x) ≤ 5 * (ρ * s) * dev L ρ G + 2 * (ρ * ρ) * N2 L (switch L S ρ s J G) := by
  refine Nat.le_trans ?_ (window_total (J := J) (L := L) (G := G) hd (fun z z' => if z / S = z' / S then next s z z' else 0) (switch L S ρ s J G)
    (fun z => Nat.le_trans (sumN_le fun z' _ => by split; exact Nat.le_refl _; exact Nat.zero_le _) (next_right L s z))
    (fun z' => Nat.le_trans (sumN_le (G := fun z => next s z z') fun z _ => by split; exact Nat.le_refl _; exact Nat.zero_le _) (next_left L s z')) fun z z' => ?_)
  · refine sumN_le fun x _ => ?_
    refine Nat.le_trans (sumN_le (G := fun y => G x y * sumN L fun x' => if x / S = x' / S then next s x x' * ad (if J x' = J x then degree L G x' else 0) ρ else 0) fun y _ => ?_) ?_
    · unfold ins
      dsimp only
      by_cases c : Inside L S s x y
      · rw [ite_eq_left c]
        rcases bit_cases (hG.le x y) with h | h
        · rw [h, Nat.zero_mul]; exact Nat.zero_le _
        rw [h, Nat.one_mul, Nat.one_mul]
        refine sumN_le fun x' _ => ?_
        rw [(hG.piece x y h).1]
        by_cases c1 : x < x' ∧ x' ≤ x + s
        · have h1 := div_between (S := S) (Nat.le_of_lt c1.1) c1.2 c.2.1.symm
          rw [ite_eq_left h1.symm, row_rect hG h1]; exact Nat.le_refl _
        · rw [show next s x x' = 0 from ite_eq_right c1, Nat.zero_mul]; exact Nat.zero_le _
      · rw [ite_eq_right c, Nat.zero_mul]; exact Nat.zero_le _
    · rw [sumN_mul_right]
      show degree L G x * _ ≤ _
      rw [← sumN_mul]
      refine Nat.le_of_eq (sumN_congr fun x' _ => ?_)
      dsimp only
      by_cases c : x / S = x' / S
      · rw [ite_eq_left c, ite_eq_left c]; grind
      · rw [ite_eq_right c, ite_eq_right c]; simp
  · by_cases c : z / S = z' / S
    · rw [ite_eq_left c]
      unfold next switch
      by_cases c1 : z < z' ∧ z' ≤ z + s
      · by_cases c2 : J z ≠ J z' ∧ ρ ≤ 2 * degree L G z ∧ ρ ≤ 2 * degree L G z'
        · rw [ite_eq_left c1, ite_eq_left c2, ite_eq_left ⟨c1.1, c1.2, c, c2⟩]; exact Nat.le_refl _
        · rw [ite_eq_right c2, Nat.mul_zero]; exact Nat.zero_le _
      · rw [ite_eq_right c1, Nat.zero_mul]; exact Nat.zero_le _
    · rw [ite_eq_right c, Nat.zero_mul]; exact Nat.zero_le _
/-- the windows before the second end -/
theorem devJ_total (hd : ∀ x, degree L G x ≤ 2 * ρ) (s : Nat) : (N2 L fun x y => ins L S s G x y * devJ L ρ (rect S G (x / S) (y / S)) s y) ≤ 5 * (ρ * s) * dev L ρ G + 2 * (ρ * ρ) * N2 L (switch L S ρ s J G) := by
  rw [N2_comm L (switch L S ρ s J G)]
  refine Nat.le_trans ?_ (window_total (J := J) (L := L) (G := G) hd (fun z z' => if z / S = z' / S then next s z' z else 0) (fun z z' => switch L S ρ s J G z' z)
    (fun z => Nat.le_trans (sumN_le (G := fun z' => next s z' z) fun z' _ => by split; exact Nat.le_refl _; exact Nat.zero_le _) (next_left L s z))
    (fun z' => Nat.le_trans (sumN_le (G := fun z => next s z' z) fun z _ => by split; exact Nat.le_refl _; exact Nat.zero_le _) (next_right L s z')) fun z z' => ?_)
  · rw [N2_comm]
    refine sumN_le fun y _ => ?_
    refine Nat.le_trans (sumN_le (G := fun x => G y x * sumN L fun y' => if y / S = y' / S then next s y' y * ad (if J y' = J y then degree L G y' else 0) ρ else 0) fun x _ => ?_) ?_
    · unfold ins
      dsimp only
      by_cases c : Inside L S s x y
      · rw [ite_eq_left c, hG.symm y x]
        rcases bit_cases (hG.le x y) with h | h
        · rw [h, Nat.zero_mul]; exact Nat.zero_le _
        rw [h, Nat.one_mul, Nat.one_mul]
        refine sumN_le fun y' _ => ?_
        rw [hG.back h]
        by_cases c1 : y' < y ∧ y ≤ y' + s
        · have h1 := div_between (S := S) (show y - s ≤ y' by omega) (Nat.le_of_lt c1.1) c.2.2.2
          have h2 : y' / S = y / S := h1.trans c.2.2.2
          rw [ite_eq_left h2.symm, col_rect hG h2]; exact Nat.le_refl _
        · rw [show next s y' y = 0 from ite_eq_right c1, Nat.zero_mul]; exact Nat.zero_le _
      · rw [ite_eq_right c, Nat.zero_mul]; exact Nat.zero_le _
    · rw [sumN_mul_right]
      show degree L G y * _ ≤ _
      rw [← sumN_mul]
      refine Nat.le_of_eq (sumN_congr fun y' _ => ?_)
      dsimp only
      by_cases c : y / S = y' / S
      · rw [ite_eq_left c, ite_eq_left c]; grind
      · rw [ite_eq_right c, ite_eq_right c]; simp
  · by_cases c : z / S = z' / S
    · rw [ite_eq_left c]
      unfold next switch
      by_cases c1 : z' < z ∧ z ≤ z' + s
      · by_cases c2 : J z ≠ J z' ∧ ρ ≤ 2 * degree L G z ∧ ρ ≤ 2 * degree L G z'
        · rw [ite_eq_left c1, ite_eq_left c2, ite_eq_left ⟨c1.1, c1.2, c.symm, Ne.symm c2.1, c2.2.2, c2.2.1⟩]; exact Nat.le_refl _
        · rw [ite_eq_right c2, Nat.mul_zero]; exact Nat.zero_le _
      · rw [ite_eq_right c1, Nat.zero_mul]; exact Nat.zero_le _
    · rw [ite_eq_right c, Nat.zero_mul]; exact Nat.zero_le _
end
end BookCrossing.Beyond
