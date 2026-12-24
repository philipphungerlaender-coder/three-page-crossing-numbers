import BookCrossing.Check.Periodic
/-! Drawings of `K_{6,n}` on three pages with at most `n² / 2` crossings (the construction of de Klerk, Pasechnik and Salazar for `m = 6`). -/
namespace BookCrossing.K6
open BookCrossing BookCrossing.Check

/-- three classes of equal size: 0|001122, 2|112200, 4|220011 -/
def plan : Plan 6 where
  c := 3
  gap x := [0, 2, 4].getD x 4
  pg x i := ([[0, 0, 1, 1, 2, 2], [1, 1, 2, 2, 0, 0], [2, 2, 0, 0, 1, 1]].getD x []).getD i 0
  W := [0, 1, 2]

theorem plan_ok : plan.Ok where
  pos := by decide
  lt := by decide +kernel
  mono := by decide +kernel
theorem plan_cost : ∀ x, x < 3 → ∀ y, y < 3 → plan.cost x y = if x = y then 3 else 0 := by decide +kernel
theorem plan_cls (p : Nat) : plan.cls p = p % 3 := by
  have h : p % 3 < 3 := Nat.mod_lt _ (by decide)
  show [0, 1, 2].getD (p % 3) 0 = p % 3
  match p % 3, h with
  | 0, _ | 1, _ | 2, _ => rfl

theorem cr_drawing (n : Nat) (p q : Fin n) (h : p < q) : cr (plan.drawing n) p q = if p.val % 3 = q.val % 3 then 3 else 0 := by
  rw [Plan.cr_drawing (by decide) plan_ok (Fin.ne_of_lt h), plan_cls, plan_cls]
  exact plan_cost _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide))

theorem count_mod (r : Nat) (hr : r < 3) : ∀ n : Nat, sumFin n (fun p => if p.val % 3 = r then 3 else 0) = 3 * ((n + 2 - r) / 3)
  | 0 => by show 0 = _; omega
  | n + 1 => by
    rw [sumFin_last]
    have := count_mod r hr n
    show sumFin n (fun p => if p.val % 3 = r then 3 else 0) + (if n % 3 = r then 3 else 0) = _
    rw [this]; split <;> omega

def total (n : Nat) : Nat := sumFin n fun p => sumFin n fun q => if p < q then (if p.val % 3 = q.val % 3 then 3 else 0) else 0

theorem total_succ (n : Nat) : total (n + 1) = total n + 3 * (n / 3) := by
  have h1 : total (n + 1) = (sumFin n fun p => (sumFin n fun q => if p < q then (if p.val % 3 = q.val % 3 then 3 else 0) else 0) + (if p.val % 3 = n % 3 then 3 else 0)) + 0 := by
    rw [total, sumFin_last]
    congr 1
    · apply sumFin_congr; intro p
      rw [sumFin_last]
      have : p.castSucc < Fin.last n := p.isLt
      rw [ite_eq_left this]; rfl
    · have : ∀ q : Fin (n + 1), ¬ Fin.last n < q := fun q h => by
        have h2 : n < q.val := h
        have h3 := q.isLt; omega
      rw [sumFin_congr fun q => ite_eq_right (this q)]
      exact sumFin_zero _
  rw [h1, sumFin_add, count_mod (n % 3) (Nat.mod_lt _ (by decide)) n]
  show total n + _ + 0 = _
  omega

theorem total_le : ∀ n : Nat, 2 * total n ≤ n * n
  | 0 => Nat.le_refl _
  | n + 1 => by
    have ih := total_le n
    have e : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by grind
    rw [total_succ, e]; omega

/-- Upper bound: `K_{6,n}` has a 3-page drawing with at most `n² / 2` crossings. -/
theorem upper_bound (n : Nat) : 2 * crossings (plan.drawing n) ≤ n * n := by
  have : crossings (plan.drawing n) = total n := by
    apply sumFin_congr; intro p
    apply sumFin_congr; intro q
    by_cases h : p < q
    · rw [ite_eq_left h, ite_eq_left h]; exact cr_drawing n p q h
    · rw [ite_eq_right h, ite_eq_right h]
  rw [this]; exact total_le n
end BookCrossing.K6
