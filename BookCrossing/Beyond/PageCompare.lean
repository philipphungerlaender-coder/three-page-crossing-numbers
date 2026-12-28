import BookCrossing.Beyond.Mismatch
/-! The comparison of the two ends of the edges, summed over all edges on one page. -/
namespace BookCrossing.Beyond
open BookCrossing.Every BookCrossing.Order

/-- the edges between the same two pieces that cross `x y` or have a common end with it -/
def kapG (L S : Nat) (G : Nat → Nat → Nat) (x y : Nat) : Nat := kap L (rect S G (x / S) (y / S)) x y
theorem N2_mul_left (L c : Nat) (F : Nat → Nat → Nat) : c * N2 L F = N2 L fun x y => c * F x y := (N2_mul L c F).symm

section
variable {L S ρ : Nat} {J : Nat → Nat} {G : Nat → Nat → Nat} (hG : Clean L S J G)
include hG
theorem col_degree (y : Nat) : (sumN L fun x => G x y) = degree L G y := sumN_congr fun x _ => hG.symm x y
theorem kap_total : (N2 L fun x y => G x y * kapG L S G x y) ≤ 4 * X G L + 2 * sumN L fun z => degree L G z * degree L G z := by
  have e1 : (N2 L fun x y => G x y * kapG L S G x y) = Q L fun x y x' y' => G x y * if (x < x' ∧ y ≤ y') ∨ (x' ≤ x ∧ y' < y) then rect S G (x / S) (y / S) x' y' else 0 :=
    N2_congr fun x y _ _ => N2_mul_left L (G x y) _
  have e2 : (Q L fun x y x' y' => if y = y' then G x y * G x' y' else 0) = sumN L fun z => degree L G z * degree L G z := by
    have h1 : (Q L fun x y x' y' => if y = y' then G x y * G x' y' else 0) = N2 L fun x y => G x y * degree L G y := by
      refine N2_congr fun x y _ hy => ?_
      rw [← col_degree hG y, ← sumN_mul]
      exact sumN_congr fun x' _ => (sum_single (fun y' => G x y * G x' y') y L).trans (ite_eq_left hy)
    rw [h1, N2_comm]
    exact sumN_congr fun y _ => by rw [sumN_mul_right, col_degree hG]
  have e3 : (Q L fun x y x' y' => if x = x' then G x y * G x' y' else 0) = sumN L fun z => degree L G z * degree L G z := by
    refine sumN_congr fun x hx => ?_
    show (sumN L fun y => sumN L fun x' => sumN L fun y' => if x = x' then G x y * G x' y' else 0) = _
    unfold degree
    rw [← sumN_mul_right]
    refine sumN_congr fun y _ => ?_
    rw [← sumN_mul]
    refine Eq.trans (sumN_congr fun x' _ => sumN_ite L (x = x') fun y' => G x y * G x' y') ?_
    exact (sum_single (fun x' => sumN L fun y' => G x y * G x' y') x L).trans (ite_eq_left hx)
  have h1 := parallel hG.toPage S
  have p1 : (Q L fun x y x' y' => par S G x x' y y') = Q L (par S G) := (Q23 L (par S G)).symm
  have p2 : (Q L fun x y x' y' => par S G x' x y' y) = Q L (par S G) := (perm4 L (par S G)).symm
  rw [e1]
  refine Nat.le_trans (m := Q L fun x y x' y' => par S G x x' y y' + par S G x' x y' y + (if y = y' then G x y * G x' y' else 0) + (if x = x' then G x y * G x' y' else 0)) (Q_le fun x y x' y' => ?_) ?_
  · unfold rect par
    rcases bit_cases (hG.le x y) with h | h
    · rw [h, Nat.zero_mul]; exact Nat.zero_le _
    have h2 := (hG.piece x y h).2
    by_cases c : (x < x' ∧ y ≤ y') ∨ (x' ≤ x ∧ y' < y)
    · rw [ite_eq_left c]
      by_cases c1 : x' / S = x / S ∧ y' / S = y / S
      · simp only [ite_eq_left c1, h, Nat.one_mul, Nat.mul_one]
        rcases c with c | c
        · rcases Nat.lt_or_ge y y' with d | d
          · rw [ite_eq_left (c := x < x' ∧ y < y' ∧ x / S = x' / S ∧ y / S = y' / S ∧ x / S ≠ y / S) ⟨c.1, d, c1.1.symm, c1.2.symm, h2⟩]; omega
          · rw [ite_eq_left (c := y = y') (by omega)]; omega
        · rcases Nat.lt_or_ge x' x with d | d
          · rw [ite_eq_left (c := x' < x ∧ y' < y ∧ x' / S = x / S ∧ y' / S = y / S ∧ x' / S ≠ y' / S) ⟨d, c.2, c1.1, c1.2, by omega⟩]; omega
          · rw [ite_eq_left (c := x = x') (by omega)]; omega
      · rw [ite_eq_right c1, Nat.mul_zero]; exact Nat.zero_le _
    · rw [ite_eq_right c, Nat.mul_zero]; exact Nat.zero_le _
  · rw [Q_add, Q_add, Q_add, p1, p2, e2, e3]; omega

omit hG in
theorem second_edge (hd : ∀ x, degree L G x ≤ 2 * ρ) {s s₁ : Nat} (hs : s₁ ≤ s) :
    (N2 L fun x y => ins L S s G x y * N2 L fun x₁ y₁ => next s₁ (x + (s - s₁)) x₁ * (rect S G (x / S) (y / S) x₁ y₁ * kap L (rect S G (x / S) (y / S)) x₁ y₁)) ≤
      2 * (ρ * s₁) * N2 L fun x y => G x y * kapG L S G x y := by
  have cnt : ∀ x₁, (sumN L fun x => next s₁ (x + (s - s₁)) x₁) ≤ s₁ := fun x₁ => by
    refine Nat.le_trans (sumN_le fun x _ => ?_) (count_interval L (x₁ - s) s₁)
    unfold next
    by_cases c : x + (s - s₁) < x₁ ∧ x₁ ≤ x + (s - s₁) + s₁
    · rw [ite_eq_left c, ite_eq_left (by omega)]; exact Nat.le_refl _
    · rw [ite_eq_right c]; exact Nat.zero_le _
  refine Nat.le_trans (m := sumN L fun x => 2 * ρ * N2 L fun x₁ y₁ => next s₁ (x + (s - s₁)) x₁ * (G x₁ y₁ * kapG L S G x₁ y₁)) (sumN_le fun x _ => ?_) ?_
  · refine Nat.le_trans (sumN_le (G := fun y => G x y * N2 L fun x₁ y₁ => next s₁ (x + (s - s₁)) x₁ * (G x₁ y₁ * kapG L S G x₁ y₁)) fun y _ => ?_) ?_
    · refine Nat.mul_le_mul (ins_le s x y) (N2_le fun x₁ y₁ _ _ => Nat.mul_le_mul_left _ ?_)
      by_cases c : x₁ / S = x / S ∧ y₁ / S = y / S
      · refine Nat.mul_le_mul (rect_le S G _ _ x₁ y₁) (Nat.le_of_eq ?_)
        unfold kapG; rw [c.1, c.2]
      · rw [show rect S G (x / S) (y / S) x₁ y₁ = 0 from ite_eq_right c, Nat.zero_mul]; exact Nat.zero_le _
    · rw [sumN_mul_right]; exact Nat.mul_le_mul_right _ (hd x)
  · rw [sumN_mul]
    have e : (sumN L fun x => N2 L fun x₁ y₁ => next s₁ (x + (s - s₁)) x₁ * (G x₁ y₁ * kapG L S G x₁ y₁)) = N2 L fun x₁ y₁ => (sumN L fun x => next s₁ (x + (s - s₁)) x₁) * (G x₁ y₁ * kapG L S G x₁ y₁) := by
      unfold N2
      rw [sumN_comm]
      refine sumN_congr fun x₁ _ => ?_
      rw [sumN_comm]
      exact sumN_congr fun y₁ _ => sumN_mul_right _ _ _
    rw [e]
    have h1 : (N2 L fun x₁ y₁ => (sumN L fun x => next s₁ (x + (s - s₁)) x₁) * (G x₁ y₁ * kapG L S G x₁ y₁)) ≤ s₁ * N2 L fun x y => G x y * kapG L S G x y := by
      rw [← N2_mul]
      exact N2_le fun x₁ y₁ _ _ => Nat.mul_le_mul_right _ (cnt x₁)
    exact Nat.le_trans (Nat.mul_le_mul_left (2 * ρ) h1) (Nat.le_of_eq (by grind))

/-- **The kinds of the vertices at the two ends of the edges on one page.** -/
theorem page_compare {e : Nat → Int} (he : ∀ x, e x = 1 ∨ e x = -1) (hc : ∀ x y, G x y = 1 → e x + e y = 0) (hd : ∀ x, degree L G x ≤ 2 * ρ) (hρ : 0 < ρ) {s s₁ : Nat} (h0 : 0 < s₁) (h1 : s₁ ≤ s) (h2 : s ≤ 128 * s₁) :
    ρ * (N2 L fun x y => ins L S s G x y * mis L e s x y) ≤ 1320 * (ρ * s) * dev L ρ G + 528 * (ρ * ρ) * N2 L (switch L S ρ s J G) + 32 * X G L + 32 * ρ * N2 L G + 4 * (ρ * s₁) * N2 L G := by
  have point : ∀ x y, x < L → y < L → ρ * s₁ * (ρ * (ins L S s G x y * mis L e s x y)) ≤
      2 * (ρ * s₁) * (2 * (ins L S s G x y * devI L ρ (rect S G (x / S) (y / S)) s x) + 2 * (ins L S s G x y * devJ L ρ (rect S G (x / S) (y / S)) s y) + 2 * (ins L S s G x y * kapG L S G x y) + 2 * (ρ * s₁) * ins L S s G x y) +
      2 * (ins L S s G x y * N2 L fun x₁ y₁ => next s₁ (x + (s - s₁)) x₁ * (rect S G (x / S) (y / S) x₁ y₁ * kap L (rect S G (x / S) (y / S)) x₁ y₁)) + 2 * (ρ * s) * (ins L S s G x y * devI L ρ (rect S G (x / S) (y / S)) s x) := by
    intro x y _ hy
    by_cases c : Inside L S s x y
    · rcases bit_cases (hG.le x y) with h | h
      · rw [show ins L S s G x y = 0 by unfold ins; rw [ite_eq_left c]; exact h]; simp
      · rw [show ins L S s G x y = 1 by unfold ins; rw [ite_eq_left c]; exact h]
        have a1 := average (R := rect S G (x / S) (y / S)) (ρ := ρ) (e := e) he (fun x' y' h' => by
          refine hc x' y' ?_
          have b1 := rect_le S G (x / S) (y / S) x' y'
          have b2 := hG.le x' y'
          omega) h1 c.1 c.2.2.1 hy fun x' => Nat.le_trans (sumN_le fun y' _ => rect_le S G _ _ x' y') (hd x')
        simp only [Nat.one_mul, Nat.mul_one]
        have e1 : devI L ρ (rect S G (x / S) (y / S)) s x * (ρ * (2 * s)) = 2 * (ρ * s) * devI L ρ (rect S G (x / S) (y / S)) s x := by grind
        rw [e1] at a1
        exact a1
    · rw [show ins L S s G x y = 0 from ite_eq_right c]; simp
  have a1 := N2_le point
  rw [N2_mul, N2_mul, N2_add, N2_add, N2_mul, N2_mul, N2_add, N2_add, N2_add, N2_mul, N2_mul, N2_mul, N2_mul, N2_mul] at a1
  have t1 := devI_total hG hd s
  have t2 := devJ_total hG hd s
  have t3 : (N2 L fun x y => ins L S s G x y * kapG L S G x y) ≤ N2 L fun x y => G x y * kapG L S G x y := N2_le fun x y _ _ => Nat.mul_le_mul_right _ (ins_le s x y)
  have t4 : N2 L (ins L S s G) ≤ N2 L G := N2_le fun x y _ _ => ins_le s x y
  have t5 := second_edge (S := S) (G := G) hd h1
  have t6 := kap_total hG
  have t7 : (sumN L fun z => degree L G z * degree L G z) ≤ 2 * ρ * N2 L G := by
    show _ ≤ 2 * ρ * sumN L fun z => degree L G z
    rw [← sumN_mul]
    exact sumN_le fun z _ => Nat.mul_le_mul_right _ (hd z)
  generalize (N2 L fun x y => ins L S s G x y * mis L e s x y) = T at *
  generalize (N2 L fun x y => ins L S s G x y * devI L ρ (rect S G (x / S) (y / S)) s x) = T1 at *
  generalize (N2 L fun x y => ins L S s G x y * devJ L ρ (rect S G (x / S) (y / S)) s y) = T2 at *
  generalize (N2 L fun x y => ins L S s G x y * kapG L S G x y) = T3 at *
  generalize (N2 L fun x y => ins L S s G x y * N2 L fun x₁ y₁ => next s₁ (x + (s - s₁)) x₁ * (rect S G (x / S) (y / S) x₁ y₁ * kap L (rect S G (x / S) (y / S)) x₁ y₁)) = T5 at *
  generalize (N2 L fun x y => G x y * kapG L S G x y) = K at *
  generalize N2 L (ins L S s G) = T4 at *
  -- we divide by `ρ * s₁`
  have b1 : 2 * (ρ * s) * T1 ≤ ρ * s₁ * (256 * T1) := by
    have := Nat.mul_le_mul_right (2 * ρ * T1) h2
    refine Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans this (Nat.le_of_eq (by grind)))
  have b2 : 2 * T5 ≤ ρ * s₁ * (4 * K) := Nat.le_trans (Nat.mul_le_mul_left 2 t5) (Nat.le_of_eq (by grind))
  have b3 : ρ * s₁ * (ρ * T) ≤ ρ * s₁ * (260 * T1 + 4 * T2 + 4 * T3 + 4 * (ρ * s₁) * T4 + 4 * K) := by
    refine Nat.le_trans a1 ?_
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left b2 _) b1) (Nat.le_of_eq (by grind))
  have b4 := Nat.le_of_mul_le_mul_left b3 (Nat.mul_pos hρ h0)
  have b5 := Nat.mul_le_mul_left (4 * (ρ * s₁)) t4
  have e1 : 1320 * (ρ * s) * dev L ρ G = 264 * (5 * (ρ * s) * dev L ρ G) := by grind
  have e2 : 528 * (ρ * ρ) * N2 L (switch L S ρ s J G) = 264 * (2 * (ρ * ρ) * N2 L (switch L S ρ s J G)) := by grind
  have e3 : 32 * ρ * N2 L G = 16 * (2 * ρ * N2 L G) := by grind
  rw [e1, e2, e3]
  omega
end
end BookCrossing.Beyond
