import BookCrossing.Beyond.Clean
/-! The lower bound for the number of crossings on a page on which all edges at a vertex go to the same piece, with the terms that we lose. -/
namespace BookCrossing.Beyond
open BookCrossing.Every BookCrossing.Order

theorem Q_swap2 (L : Nat) (H : Nat → Nat → Nat → Nat → Nat) : (Q L fun x y z w => H x w z y) = Q L H := by
  rw [Q23, Q34, Q23]
/-- `∑ r < d, (ρ - r)²` -/
def gam (ρ d : Nat) : Nat := sumN d fun r => (ρ - r) * (ρ - r)
theorem squares (w : Nat) : 6 * gam w w = w * (w + 1) * (2 * w + 1) := by
  have h : ∀ w, 6 * sumN w (fun i => (i + 1) * (i + 1)) = w * (w + 1) * (2 * w + 1) := fun w => by
    induction w with
    | zero => rfl
    | succ w ih => simp only [sumN]; rw [Nat.mul_add, ih]; grind
  rw [← h w]
  congr 1
  unfold gam
  rw [← sumN_rev]
  exact sumN_congr fun i hi => by rw [show w - (w - 1 - i) = i + 1 by omega]
/-- a vertex with fewer than `ρ` edges -/
theorem gam_missing (ρ d : Nat) : 3 * gam ρ d + (ρ - d) * (ρ - d) * (ρ - d) ≤ 3 * gam ρ ρ := by
  rcases Nat.le_total d ρ with h | h
  · obtain ⟨w, rfl⟩ : ∃ w, ρ = d + w := ⟨ρ - d, by omega⟩
    have h1 := squares w
    have h2 : gam (d + w) (d + w) = gam (d + w) d + gam w w := by
      unfold gam
      rw [sumN_split]
      congr 1
      exact sumN_congr fun i _ => by rw [show d + w - (d + i) = w - i by omega]
    rw [h2, Nat.add_sub_cancel_left]
    have h3 : w * (w + 1) * (2 * w + 1) = 2 * (w * w * w) + 3 * (w * w) + w := by grind
    omega
  · obtain ⟨w, rfl⟩ : ∃ w, d = ρ + w := ⟨d - ρ, by omega⟩
    have h2 : gam ρ (ρ + w) = gam ρ ρ := by
      unfold gam
      rw [sumN_split, sumN_congr (n := w) (G := fun _ => 0) fun i _ => by rw [show ρ - (ρ + i) = 0 by omega], sumN_zero, Nat.add_zero]
    rw [h2, show ρ - (ρ + w) = 0 by omega]; omega
theorem gam_le (ρ d : Nat) : gam ρ d ≤ gam ρ ρ := by have := gam_missing ρ d; omega
/-- the contribution of one edge -/
theorem edge_ineq (u l ρ : Nat) : ρ * ρ + (ρ - (u + l)) * (ρ - (u + l)) ≤ 2 * (u * l) + (ρ - u) * (ρ - u) + (ρ - l) * (ρ - l) := by
  rcases Nat.le_total (u + l) ρ with h | h
  · obtain ⟨w, rfl⟩ : ∃ w, ρ = u + l + w := ⟨ρ - (u + l), by omega⟩
    rw [show u + l + w - (u + l) = w by omega, show u + l + w - u = l + w by omega, show u + l + w - l = u + w by omega]
    grind
  · rw [show ρ - (u + l) = 0 by omega]
    rcases Nat.le_total u ρ with h1 | h1
    · rcases Nat.le_total l ρ with h2 | h2
      · obtain ⟨a, rfl⟩ : ∃ a, ρ = u + a := ⟨ρ - u, by omega⟩
        obtain ⟨e, rfl⟩ : ∃ e, l = a + e := ⟨l - a, by omega⟩
        obtain ⟨f, rfl⟩ : ∃ f, u = e + f := ⟨u - e, by omega⟩
        rw [show e + f + a - (e + f) = a by omega, show e + f + a - (a + e) = f by omega]
        grind
      · obtain ⟨a, rfl⟩ : ∃ a, ρ = u + a := ⟨ρ - u, by omega⟩
        have h3 := Nat.mul_le_mul_left u h2
        rw [show u + a - u = a by omega]
        grind
    · rcases Nat.le_total l ρ with h2 | h2
      · obtain ⟨a, rfl⟩ : ∃ a, ρ = l + a := ⟨ρ - l, by omega⟩
        have h3 := Nat.mul_le_mul_right l h1
        rw [show l + a - l = a by omega]
        grind
      · have h3 := Nat.mul_le_mul h1 h2
        omega

section
variable (L S ρ : Nat) (J : Nat → Nat) (G : Nat → Nat → Nat)
/-- number of neighbours of `x` before `y` -/
def rk (x y : Nat) : Nat := sumN y (G x)
/-- number of neighbours of `y` behind `x` -/
def lk (x y : Nat) : Nat := after L (fun x' => G x' y) x
/-- the term that we lose at an edge -/
def gapE (x y : Nat) : Nat := (ρ - (rk G x y + lk L G x y)) * (ρ - (rk G x y + lk L G x y))
/-- the crossings that belong to a pair of positions without an edge -/
def hole (x y : Nat) : Nat := if (y / S = J x ∧ x / S = J y ∧ x / S ≠ y / S) ∧ G x y = 0 then 2 * (rk G x y * lk L G x y) else 0
end

section
variable {L S : Nat} {J : Nat → Nat} {G : Nat → Nat → Nat} (hG : Clean L S J G)
include hG
theorem Clean.back {x y : Nat} (h : G x y = 1) : x / S = J y := (hG.piece y x (by rw [hG.symm y x]; exact h)).1
theorem corners : (N2 L fun x y => if y / S = J x ∧ x / S = J y ∧ x / S ≠ y / S then rk G x y * lk L G x y else 0) ≤ 2 * X G L := by
  have e : (N2 L fun x y => if y / S = J x ∧ x / S = J y ∧ x / S ≠ y / S then rk G x y * lk L G x y else 0) =
      Q L fun x y y1 x1 => (if y / S = J x ∧ x / S = J y ∧ x / S ≠ y / S then if y1 < y then G x y1 else 0 else 0) * if x < x1 then G x1 y else 0 := by
    rw [← Q_mul2 L (fun x y y1 => if y / S = J x ∧ x / S = J y ∧ x / S ≠ y / S then if y1 < y then G x y1 else 0 else 0) fun x y x1 => if x < x1 then G x1 y else 0]
    refine N2_congr fun x y _ hy => ?_
    show _ = (sumN L fun y1 => if y / S = J x ∧ x / S = J y ∧ x / S ≠ y / S then if y1 < y then G x y1 else 0 else 0) * _
    rw [sumN_ite, sumN_lt _ y L (Nat.le_of_lt hy)]
    split
    · rfl
    · rw [Nat.zero_mul]
  rw [e]
  refine Nat.le_trans ?_ (parallel hG.toPage S)
  rw [← Q_swap2 L (par S G)]
  refine Q_le fun x y y1 x1 => ?_
  by_cases c1 : y / S = J x ∧ x / S = J y ∧ x / S ≠ y / S
  · rw [ite_eq_left c1]
    by_cases c2 : y1 < y
    · by_cases c3 : x < x1
      · rw [ite_eq_left c2, ite_eq_left c3]
        rcases bit_cases (hG.le x y1) with h1 | h1
        · rw [h1, Nat.zero_mul]; exact Nat.zero_le _
        rcases bit_cases (hG.le x1 y) with h2 | h2
        · rw [h2, Nat.mul_zero]; exact Nat.zero_le _
        have h3 := hG.piece x y1 h1
        have h4 := hG.back h2
        unfold par
        rw [ite_eq_left ⟨c3, c2, by omega, by omega, h3.2⟩]
        exact Nat.le_refl _
      · rw [ite_eq_right c3, Nat.mul_zero]; exact Nat.zero_le _
    · rw [ite_eq_right c2, Nat.zero_mul]; exact Nat.zero_le _
  · rw [ite_eq_right c1, Nat.zero_mul]; exact Nat.zero_le _
theorem base (ρ : Nat) : (N2 L fun x y => G x y * (ρ * ρ + gapE L ρ G x y)) + N2 L (hole L S J G) ≤ 4 * X G L + 2 * sumN L fun z => gam ρ (degree L G z) := by
  have h1 := corners hG
  have h2 : (N2 L fun x y => G x y * ((ρ - rk G x y) * (ρ - rk G x y))) = sumN L fun z => gam ρ (degree L G z) :=
    sumN_congr fun x _ => rank_sum (hG.le x) (fun r => (ρ - r) * (ρ - r)) L
  have h3 : (N2 L fun x y => G x y * ((ρ - lk L G x y) * (ρ - lk L G x y))) = sumN L fun z => gam ρ (degree L G z) := by
    rw [N2_comm]
    refine sumN_congr fun y _ => ?_
    have h := rank_sum' (fun r => (ρ - r) * (ρ - r)) L (fun x => G x y) fun x => hG.le x y
    refine Eq.trans h ?_
    unfold gam degree
    rw [sumN_congr (F := fun x => G x y) (G := fun x => G y x) fun x _ => hG.symm x y]
  rw [Nat.two_mul (sumN L _), show 4 * X G L = 2 * (2 * X G L) by omega]
  refine Nat.le_trans ?_ (Nat.add_le_add (Nat.mul_le_mul_left 2 h1) (Nat.le_of_eq (congr (congrArg HAdd.hAdd h2) h3)))
  rw [← N2_mul, ← N2_add, ← N2_add, ← N2_add]
  · refine N2_le fun x y _ _ => ?_
    unfold hole gapE
    rcases bit_cases (hG.le x y) with h | h
    · rw [h]
      by_cases c : y / S = J x ∧ x / S = J y ∧ x / S ≠ y / S
      · rw [ite_eq_left ⟨c, rfl⟩, ite_eq_left c]; omega
      · rw [ite_eq_right fun h' => c h'.1]; omega
    · have h4 := hG.piece x y h
      rw [h, ite_eq_right (by omega), ite_eq_left ⟨h4.1, hG.back h, h4.2⟩]
      have := edge_ineq (rk G x y) (lk L G x y) ρ
      omega
end
end BookCrossing.Beyond
