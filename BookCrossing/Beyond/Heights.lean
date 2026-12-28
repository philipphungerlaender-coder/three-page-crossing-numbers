import BookCrossing.Beyond.PageCompare
/-! If all vertices have about `ρ` edges on a page, then every edge cuts off about as many vertices of one kind as of the other kind. -/
namespace BookCrossing.Beyond
open BookCrossing.Every BookCrossing.Order

/-- `1` for a position between `x` and `y` -/
def inner (x y z : Nat) : Nat := if x < z ∧ z < y then 1 else 0
theorem inner_le (x y z : Nat) : inner x y z ≤ 1 := by unfold inner; split <;> omega
/-- the edges that leave the interval between `x` and `y` -/
def leave (L : Nat) (G : Nat → Nat → Nat) (x y : Nat) : Nat := N2 L fun z w => if inner x y z = 1 ∧ inner x y w = 0 then G z w else 0
/-- the sum of the signs between `x` and `y` -/
def height (L : Nat) (e : Nat → Int) (x y : Nat) : Int := S L fun z => inner x y z * e z

section
variable {L ρ : Nat} {G : Nat → Nat → Nat} (hG : Page L G) {e : Nat → Int} (he : ∀ x, e x = 1 ∨ e x = -1) (hc : ∀ x y, G x y = 1 → e x + e y = 0)
include hG he hc
theorem height_bound (x y : Nat) : ρ * (height L e x y).natAbs ≤ dev L ρ G + leave L G x y := by
  have h1 := window_sign (L := L) (ρ := ρ) he (inner x y) (degree L G) (inner_le x y)
  have h2 : (sumN L fun i => inner x y i * ad (degree L G i) ρ) ≤ dev L ρ G := sumN_le fun z _ => Nat.le_trans (Nat.mul_le_mul_right _ (inner_le x y z)) (Nat.le_of_eq (Nat.one_mul _))
  -- the edges inside of the interval cancel
  have h3 : S2 L (fun z w => (inner x y z : Int) * inner x y w * G z w * e z) = 0 := by
    have a1 : S2 L (fun z w => (inner x y z : Int) * inner x y w * G z w * e z) + S2 L (fun z w => (inner x y w : Int) * inner x y z * G w z * e w) = 0 := by
      rw [← S2_add]
      refine S_eq_zero fun z _ => S_eq_zero fun w _ => ?_
      dsimp only
      rw [hG.symm w z]
      rcases bit_cases (hG.le z w) with h | h
      · rw [h]; simp
      · have := hc z w h
        rw [show e w = - e z by omega]; grind
    have a2 := S2_comm (L := L) fun z w => (inner x y w : Int) * inner x y z * G w z * e w
    omega
  have h4 : S L (fun z => (inner x y z : Int) * (e z * degree L G z)) = S2 L (fun z w => (inner x y z : Int) * inner x y w * G z w * e z) + S2 L fun z w => (inner x y z : Int) * (1 - inner x y w) * G z w * e z := by
    rw [← S2_add]
    refine S_ext (fun z => ?_) L
    unfold degree
    rw [← S_cast, ← S_mul, ← S_mul]
    exact S_ext (fun w => by grind) L
  have h5 := S2_bd (L := L) (F := fun z w => (inner x y z : Int) * (1 - inner x y w) * G z w * e z) (H := fun z w => if inner x y z = 1 ∧ inner x y w = 0 then G z w else 0) fun z w => by
    rcases bit_cases (inner_le x y z) with a | a <;> rcases bit_cases (inner_le x y w) with b | b <;> rcases he z with c | c <;> rw [a, b, c] <;> simp <;> omega
  have h6 : ((ρ * (height L e x y).natAbs : Nat) : Int) = (ρ * height L e x y).natAbs := by rw [Int.natAbs_mul]; simp
  unfold height leave at *
  omega
omit he hc in
theorem leave_total : (N2 L fun x y => if x < y then G x y * leave L G x y else 0) ≤ 2 * X G L + 2 * sumN L fun z => degree L G z * degree L G z := by
  have e1 : (N2 L fun x y => if x < y then G x y * leave L G x y else 0) = Q L fun x y z w => if x < y then G x y * (if inner x y z = 1 ∧ inner x y w = 0 then G z w else 0) else 0 := by
    refine N2_congr fun x y _ _ => ?_
    by_cases c : x < y
    · rw [ite_eq_left c]
      refine (N2_mul_left L (G x y) _).trans (N2_congr fun z w _ _ => ?_)
      dsimp only
      rw [ite_eq_left c]
    · rw [ite_eq_right c]
      exact ((sumN_congr fun z _ => (sumN_congr fun w _ => ite_eq_right c).trans (sumN_zero L)).trans (sumN_zero L)).symm
  have e2 : (Q L fun x y z w => if x = w then G x y * G z w else 0) = sumN L fun z => degree L G z * degree L G z := by
    refine sumN_congr fun x hx => ?_
    show (sumN L fun y => sumN L fun z => sumN L fun w => if x = w then G x y * G z w else 0) = _
    unfold degree
    rw [← sumN_mul_right]
    refine sumN_congr fun y _ => ?_
    rw [← sumN_mul]
    refine sumN_congr fun z _ => ?_
    exact (sum_single (fun w => G x y * G z w) x L).trans ((ite_eq_left hx).trans (by rw [hG.symm z x]))
  have e3 : (Q L fun x y z w => if y = w then G x y * G z w else 0) = sumN L fun z => degree L G z * degree L G z := by
    rw [Q12]
    refine sumN_congr fun y hy => ?_
    show (sumN L fun x => sumN L fun z => sumN L fun w => if y = w then G x y * G z w else 0) = _
    unfold degree
    rw [← sumN_mul_right]
    refine sumN_congr fun x _ => ?_
    rw [← sumN_mul]
    refine sumN_congr fun z _ => ?_
    exact (sum_single (fun w => G x y * G z w) y L).trans ((ite_eq_left hy).trans (by rw [hG.symm z y, hG.symm x y]))
  have p1 : (Q L fun x y z w => cr4 G w x z y) = X G L := (Q23 L fun x y z w => cr4 G w x z y).trans ((Q_turn L (cr4 G)).trans (X_full G L))
  have p2 : (Q L fun x y z w => cr4 G x z y w) = X G L := by rw [← X_full, Q23]
  rw [e1]
  refine Nat.le_trans (m := Q L fun x y z w => cr4 G w x z y + cr4 G x z y w + (if x = w then G x y * G z w else 0) + (if y = w then G x y * G z w else 0)) (Q_le fun x y z w => ?_) ?_
  · by_cases c : x < y
    · rw [ite_eq_left c]
      by_cases c1 : inner x y z = 1 ∧ inner x y w = 0
      · rw [ite_eq_left c1]
        unfold inner at c1
        have c2 : x < z ∧ z < y := by
          by_cases d : x < z ∧ z < y
          · exact d
          · rw [ite_eq_right d] at c1; omega
        have c3 : ¬ (x < w ∧ w < y) := fun d => by rw [ite_eq_left (c := x < w ∧ w < y) d] at c1; omega
        unfold cr4
        rcases Nat.lt_trichotomy w x with d | d | d
        · rw [ite_eq_left (c := w < x ∧ x < z ∧ z < y) ⟨d, c2⟩, hG.symm w z, Nat.mul_comm (G z w)]; omega
        · rw [ite_eq_left (c := x = w) d.symm]; omega
        · rcases Nat.lt_or_ge y w with d' | d'
          · rw [ite_eq_left (c := x < z ∧ z < y ∧ y < w) ⟨c2.1, c2.2, d'⟩]; omega
          · rw [ite_eq_left (c := y = w) (by omega)]; omega
      · rw [ite_eq_right c1, Nat.mul_zero]; exact Nat.zero_le _
    · rw [ite_eq_right c]; exact Nat.zero_le _
  · rw [Q_add, Q_add, Q_add, p1, p2, e2, e3]; omega
/-- **The heights at the two ends of the edges on one page.** -/
theorem page_heights : ρ * (N2 L fun x y => if x < y then G x y * (height L e x y).natAbs else 0) ≤ ρ * L * dev L ρ G + 2 * X G L + 2 * (L * N2 L G) := by
  have h1 := leave_total hG
  have h2 : (sumN L fun z => degree L G z * degree L G z) ≤ L * N2 L G := by
    show _ ≤ L * sumN L fun z => degree L G z
    rw [← sumN_mul]
    refine sumN_le fun z _ => Nat.mul_le_mul_right _ ?_
    refine Nat.le_trans (sumN_le fun w _ => hG.le z w) (Nat.le_of_eq ?_)
    rw [sumN_const, Nat.mul_one]
  have h3 : 2 * (N2 L fun x y => if x < y then G x y else 0) ≤ N2 L G := by
    rw [Nat.two_mul]
    have : (N2 L fun x y => if x < y then G x y else 0) = N2 L fun x y => if y < x then G x y else 0 := by
      rw [N2_comm]
      exact N2_congr fun x y _ _ => by rw [hG.symm y x]
    rw (occs := .pos [2]) [this]
    rw [← N2_add]
    refine N2_le fun x y _ _ => ?_
    by_cases c : x < y
    · rw [ite_eq_left c, ite_eq_right (by omega)]; exact Nat.le_refl _
    · rw [ite_eq_right c]; split <;> omega
  have h4 : N2 L G ≤ L * ρ + dev L ρ G := by
    unfold dev
    rw [← sumN_const, ← sumN_add]
    exact sumN_le fun z _ => by show degree L G z ≤ _; unfold ad; omega
  rcases Nat.le_total (N2 L fun x y => if x < y then G x y else 0) (ρ * L) with h5 | h5
  · have h6 : ρ * (N2 L fun x y => if x < y then G x y * (height L e x y).natAbs else 0) ≤ (N2 L fun x y => if x < y then G x y else 0) * dev L ρ G + N2 L fun x y => if x < y then G x y * leave L G x y else 0 := by
      rw [Nat.mul_comm (N2 L _) (dev L ρ G), N2_mul_left, N2_mul_left, ← N2_add]
      refine N2_le fun x y _ _ => ?_
      by_cases c : x < y
      · rw [ite_eq_left c, ite_eq_left c, ite_eq_left c]
        have := Nat.mul_le_mul_left (G x y) (height_bound (ρ := ρ) hG he hc x y)
        refine Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans this (Nat.le_of_eq (by grind)))
      · rw [ite_eq_right c, Nat.mul_zero]; exact Nat.zero_le _
    have h7 := Nat.mul_le_mul_right (dev L ρ G) h5
    omega
  · have h6 : ∀ x y, (height L e x y).natAbs ≤ L := fun x y => by
      have a1 := S_bd (n := L) (F := fun z => (inner x y z : Int) * e z) (H := inner x y) fun i _ => by rcases he i with h | h <;> rw [h] <;> omega
      have a2 : sumN L (inner x y) ≤ L := by
        refine Nat.le_trans (sumN_le fun z _ => inner_le x y z) (Nat.le_of_eq ?_)
        rw [sumN_const, Nat.mul_one]
      unfold height; omega
    have h7 : (N2 L fun x y => if x < y then G x y * (height L e x y).natAbs else 0) ≤ L * N2 L fun x y => if x < y then G x y else 0 := by
      rw [N2_mul_left]
      refine N2_le fun x y _ _ => ?_
      by_cases c : x < y
      · rw [ite_eq_left c, ite_eq_left c, Nat.mul_comm]; exact Nat.mul_le_mul_right _ (h6 x y)
      · rw [ite_eq_right c]; exact Nat.zero_le _
    have h8 : (N2 L fun x y => if x < y then G x y else 0) ≤ dev L ρ G := by rw [Nat.mul_comm L ρ] at h4; omega
    have h9 := Nat.mul_le_mul_left ρ (Nat.le_trans h7 (Nat.mul_le_mul_left L h8))
    rw [← Nat.mul_assoc] at h9
    omega
end
end BookCrossing.Beyond
