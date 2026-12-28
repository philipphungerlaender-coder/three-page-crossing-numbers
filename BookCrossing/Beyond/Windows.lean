import BookCrossing.Beyond.Scales
/-! Windows on the line and on the circle, and the positions close to the ends of the pieces. -/
namespace BookCrossing.Beyond
open BookCrossing.Every BookCrossing.Order

section
variable {β : Nat → Nat} {L : Nat} (hp : ∀ x, β (x + L) = β x)
include hp in
/-- Inside of the line, the windows on the circle are the windows on the line. -/
theorem ends_eq {s x y : Nat} (hx : x + s < L) (hy : s ≤ y) (hy' : y < L) : ends L (sg β) s x y = Dp β s x + Dm β L s y := by
  have h1 := S_window (sg β) (next s x) (L := L) (a := x + 1) (l := s) (by omega) fun i => by
    unfold next
    by_cases c : x < i ∧ i ≤ x + s
    · rw [ite_eq_left c, ite_eq_left (by omega)]
    · rw [ite_eq_right c, ite_eq_right (by omega)]
  have h2 := S_window (sg β) (fun y' => next s y' y) (L := L) (a := y - s) (l := s) (by omega) fun i => by
    unfold next
    by_cases c : i < y ∧ y ≤ i + s
    · rw [ite_eq_left c, ite_eq_left (by omega)]
    · rw [ite_eq_right c, ite_eq_right (by omega)]
  have h3 : Dp β s x = S s fun i => sg β (x + 1 + i) := S_ext (fun i => by rw [show x + (i + 1) = x + 1 + i by omega]) s
  have h4 : Dm β L s y = S s fun i => sg β (y - s + i) := by
    rw [← S_rev (fun i => sg β (y - s + i)) s]
    exact S_congr fun i hi => by rw [show y + (L - (i + 1)) = y - s + (s - 1 - i) + L by omega, sg_per hp]
  unfold ends
  rw [h1, h2, h3, h4]
omit hp in
theorem height_eq {x y : Nat} (h : x < y) (hy : y ≤ L) : height L (sg β) x y = ht β y - ht β (x + 1) := by
  have h1 := S_window (sg β) (inner x y) (L := L) (a := x + 1) (l := y - (x + 1)) (by omega) fun i => by
    unfold inner
    by_cases c : x < i ∧ i < y
    · rw [ite_eq_left c, ite_eq_left (by omega)]
    · rw [ite_eq_right c, ite_eq_right (by omega)]
  have h2 := S_append (sg β) (x + 1) (y - (x + 1))
  rw [show x + 1 + (y - (x + 1)) = y by omega] at h2
  unfold height ht
  rw [h1, h2]; omega
end

/-! ## Positions close to the ends of the pieces -/
theorem sumN_grid (F : Nat → Nat) (S : Nat) : ∀ P, sumN (P * S) F = sumN P fun j => sumN S fun r => F (S * j + r)
  | 0 => by rw [Nat.zero_mul]; rfl
  | P + 1 => by
    rw [Nat.succ_mul, sumN_split, sumN_grid F S P]
    show _ = _ + sumN S fun r => F (S * P + r)
    rw [Nat.mul_comm P S]
theorem piece_eq {S j r : Nat} (hr : r < S) : (S * j + r) / S = j := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
/-- the positions whose window leaves the piece on the right -/
theorem bound_right (S i P : Nat) : sumN (P * S) (fun x => if (x + i) / S = x / S then 0 else 1) ≤ P * i := by
  rw [sumN_grid, ← sumN_const]
  refine sumN_le fun j _ => Nat.le_trans (sumN_le fun r hr => ?_) (count_interval S (S - i) i)
  rw [piece_eq hr]
  by_cases c : r + i < S
  · rw [show S * j + r + i = S * j + (r + i) by omega, piece_eq c, ite_eq_left rfl]; exact Nat.zero_le _
  · rw [ite_eq_left (c := S - i ≤ r ∧ r < S - i + i) (by omega)]; split <;> omega
/-- the positions whose window leaves the piece on the left -/
theorem bound_left (S i P : Nat) : sumN (P * S) (fun y => if i ≤ y ∧ (y - i) / S = y / S then 0 else 1) ≤ P * i := by
  rw [sumN_grid, ← sumN_const]
  refine sumN_le fun j _ => Nat.le_trans (sumN_le fun r hr => ?_) (count_interval S 0 i)
  rw [piece_eq hr]
  by_cases c : i ≤ r
  · rw [show S * j + r - i = S * j + (r - i) by omega, piece_eq (by omega), ite_eq_left ⟨by omega, rfl⟩]; exact Nat.zero_le _
  · rw [ite_eq_left (c := 0 ≤ r ∧ r < 0 + i) (by omega)]; split <;> omega
theorem shift_sum (H : Nat → Nat) (L a : Nat) : ∀ t, (sumN t fun i => if a + i < L then H (a + i) else 0) ≤ sumN L fun x => if a ≤ x ∧ x < a + t then H x else 0
  | 0 => Nat.zero_le _
  | t + 1 => by
    have ih := shift_sum H L a t
    have h1 := sum_single H (a + t) L
    have h2 : (sumN L fun x => if a ≤ x ∧ x < a + t then H x else 0) + (sumN L fun x => if a + t = x then H x else 0) ≤ sumN L fun x => if a ≤ x ∧ x < a + (t + 1) then H x else 0 := by
      rw [← sumN_add]
      refine sumN_le fun x _ => ?_
      by_cases c1 : a ≤ x ∧ x < a + t
      · rw [ite_eq_left c1, ite_eq_right (c := a + t = x) (by omega), ite_eq_left (by omega)]; omega
      · by_cases c2 : a + t = x
        · rw [ite_eq_right c1, ite_eq_left c2, ite_eq_left (by omega)]; omega
        · rw [ite_eq_right c1, ite_eq_right c2]; omega
    simp only [sumN]
    omega
/-- the number of close pairs of vertices of different kinds in the same piece -/
theorem close_count (β : Nat → Nat) (S P t : Nat) : (sumN t fun i => dist β (P * S) (i + 1)) ≤ N2 (P * S) (closeP S t β) + P * t * t := by
  rcases Nat.eq_zero_or_pos S with h0 | hS
  · subst h0
    rw [Nat.mul_zero]
    exact Nat.le_trans (Nat.le_of_eq ((sumN_congr (G := fun _ => 0) fun _ _ => rfl).trans (sumN_zero t))) (Nat.zero_le _)
  have h1 : (sumN t fun i => sumN (P * S) fun x => if (x + (i + 1)) / S = x / S then 0 else 1) ≤ P * t * t := by
    refine Nat.le_trans (sumN_le (G := fun _ => P * t) fun i hi => Nat.le_trans (bound_right S (i + 1) P) (Nat.mul_le_mul_left P (by omega))) (Nat.le_of_eq ?_)
    rw [sumN_const, Nat.mul_comm]
  have h2 : (sumN t fun i => sumN (P * S) fun x => if (x + (i + 1)) / S = x / S then ne01 β x (x + (i + 1)) else 0) ≤ N2 (P * S) (closeP S t β) := by
    rw [sumN_comm]
    refine sumN_le fun x hx => ?_
    refine Nat.le_trans (sumN_le (G := fun i => if x + 1 + i < P * S then (fun x' => if x / S = x' / S then ne01 β x x' else 0) (x + 1 + i) else 0) fun i _ => ?_) (Nat.le_trans (shift_sum (fun x' => if x / S = x' / S then ne01 β x x' else 0) (P * S) (x + 1) t) (sumN_le fun x' _ => ?_))
    · by_cases c : (x + (i + 1)) / S = x / S
      · have h3 : x / S < P := by rw [Nat.mul_comm] at hx; exact Nat.div_lt_of_lt_mul hx
        have h4 : x + (i + 1) < P * S := (Nat.div_lt_iff_lt_mul hS).1 (by omega)
        rw [ite_eq_left c, ite_eq_left (by omega)]
        dsimp only
        rw [show x + 1 + i = x + (i + 1) by omega, ite_eq_left c.symm]; exact Nat.le_refl _
      · rw [ite_eq_right c]; exact Nat.zero_le _
    · unfold closeP ne01
      by_cases c : x + 1 ≤ x' ∧ x' < x + 1 + t
      · rw [ite_eq_left c]
        by_cases c1 : x / S = x' / S
        · rw [ite_eq_left c1]
          by_cases c2 : β x = β x'
          · rw [ite_eq_left c2]; exact Nat.zero_le _
          · rw [ite_eq_right c2, ite_eq_left (by omega)]; exact Nat.le_refl _
        · rw [ite_eq_right c1]; exact Nat.zero_le _
      · rw [ite_eq_right c]; exact Nat.zero_le _
  refine Nat.le_trans ?_ (Nat.add_le_add h2 h1)
  rw [← sumN_add]
  refine sumN_le fun i _ => ?_
  unfold dist
  rw [← sumN_add]
  refine sumN_le fun x _ => ?_
  have := ne01_le β x (x + (i + 1))
  by_cases c : (x + (i + 1)) / S = x / S
  · rw [ite_eq_left c, ite_eq_left c]; omega
  · rw [ite_eq_right c, ite_eq_right c]; omega
end BookCrossing.Beyond
