import BookCrossing.Ratio.Family
/-!
# Drawings of `K_{m,n}` for `m = 3 a + 1` with further changed edges

As in `Ratio/Family.lean`, the classes of the second part have `Y0`, `Y1` and `Y2` vertices. Now two vertices on each side of the seventh block of that file have changed edges to this block: the first one to all of its vertices, and the second one to the `v` last
or to the `u` first ones. So this block is divided into blocks with `u`, `x + 1` and `v` vertices, where `u + x + v + 1 = a - 1`. The other blocks have `a - 1, 1, 1, 1, a - 2, 1` and `1` vertices.
The second part has vertices of ten types with the multiplicities `Y0 - N, N, Y1 - l, l - 2, 1, 1, 1, 1, k - 2, Y2 - k`. The script `stairs.py` counts the crossings of these drawings directly.
-/
namespace BookCrossing.Ratio.Stairs
open BookCrossing BookCrossing.Check BookCrossing.Num BookCrossing.Blocks BookCrossing.Ratio

/-- kind of a block: `0` for one vertex, `1` for `a - 1`, `2` for `a - 2`, and `3`, `4`, `5` for `u`, `x + 1`, `v` vertices -/
def sy (I : Nat) : Nat := [1, 0, 0, 0, 2, 0, 3, 4, 5, 0].getD I 0
/-- `a - 1` -/
def D (u x v : Nat) : Nat := u + x + v + 1
def va (u x v s : Nat) : Nat := [1, u + x + v + 1, u + x + v, u, x + 1, v].getD s 1
/-- sizes of the blocks -/
def k (u x v I : Nat) : Nat := va u x v (sy I)
/-- block of a vertex -/
def blk (u x v i : Nat) : Nat := if i < u + x + v + 1 then 0 else if i < u + x + v + 2 then 1 else if i < u + x + v + 3 then 2 else if i < u + x + v + 4 then 3 else if i < 2 * (u + x + v) + 4 then 4 else
  if i < 2 * (u + x + v) + 5 then 5 else if i < 2 * (u + x + v) + 5 + u then 6 else if i < 2 * (u + x + v) + 6 + u + x then 7 else if i < 3 * (u + x + v) + 6 then 8 else 9
/-- the gap of a type: number of blocks before it -/
def G (x : Nat) : Nat := [2, 2, 6, 6, 6, 6, 9, 9, 9, 9].getD x 9
/-- page of the edges of a type to a block -/
def tab (x I : Nat) : Fin 3 := (([[1, 0, 2, 2, 2, 2, 0, 0, 0, 1], [1, 0, 2, 1, 2, 2, 0, 0, 0, 1], [2, 2, 0, 0, 0, 1, 1, 1, 1, 2], [2, 0, 0, 0, 0, 1, 1, 1, 1, 2], [2, 0, 0, 0, 0, 1, 1, 1, 0, 2], [2, 0, 0, 0, 0, 1, 0, 0, 0, 2], [0, 0, 0, 1, 1, 1, 0, 0, 0, 2], [0, 0, 0, 1, 1, 1, 0, 2, 2, 2], [0, 0, 0, 1, 1, 1, 2, 2, 2, 2], [0, 0, 1, 1, 1, 1, 2, 2, 2, 2]] : List (List (Fin 3))).getD x []).getD I 0
/-- the second part: the types with their multiplicities -/
def mult (x0 x1 x2 x3 x8 x9 : Nat) : List (Nat × Nat) := [(0, x0), (1, x1), (2, x2), (3, x3), (4, 1), (5, 1), (6, 1), (7, 1), (8, x8), (9, x9)]
def plan (u x v : Nat) (L : List (Nat × Nat)) : Plan (3 * D u x v + 4) where
  c := 10
  gap y := off (k u x v) (G y)
  pg y i := tab y (blk u x v i)
  W := spread L

theorem off_ten (u x v : Nat) : off (k u x v) 10 = 3 * D u x v + 4 := by
  simp [off, sumN, k, va, sy, D]; omega
theorem blk_off (u x v : Nat) : ∀ I, I < 10 → ∀ t, t < k u x v I → blk u x v (off (k u x v) I + t) = I := by
  intro I hI t ht
  rcases (by omega : I = 0 ∨ I = 1 ∨ I = 2 ∨ I = 3 ∨ I = 4 ∨ I = 5 ∨ I = 6 ∨ I = 7 ∨ I = 8 ∨ I = 9) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ht : t < u + x + v + 1 := ht
    show blk u x v (0 + t) = 0
    unfold blk
    rw [ite_eq_left (by omega)]
  · have ht : t < 1 := ht
    show blk u x v (0 + (u + x + v + 1) + t) = 1
    unfold blk
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · have ht : t < 1 := ht
    show blk u x v (0 + (u + x + v + 1) + 1 + t) = 2
    unfold blk
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · have ht : t < 1 := ht
    show blk u x v (0 + (u + x + v + 1) + 1 + 1 + t) = 3
    unfold blk
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · have ht : t < u + x + v := ht
    show blk u x v (0 + (u + x + v + 1) + 1 + 1 + 1 + t) = 4
    unfold blk
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · have ht : t < 1 := ht
    show blk u x v (0 + (u + x + v + 1) + 1 + 1 + 1 + (u + x + v) + t) = 5
    unfold blk
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · have ht : t < u := ht
    show blk u x v (0 + (u + x + v + 1) + 1 + 1 + 1 + (u + x + v) + 1 + t) = 6
    unfold blk
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · have ht : t < x + 1 := ht
    show blk u x v (0 + (u + x + v + 1) + 1 + 1 + 1 + (u + x + v) + 1 + u + t) = 7
    unfold blk
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · have ht : t < v := ht
    show blk u x v (0 + (u + x + v + 1) + 1 + 1 + 1 + (u + x + v) + 1 + u + (x + 1) + t) = 8
    unfold blk
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · have ht : t < 1 := ht
    show blk u x v (0 + (u + x + v + 1) + 1 + 1 + 1 + (u + x + v) + 1 + u + (x + 1) + v + t) = 9
    unfold blk
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem cost_eq (u x v : Nat) (L : List (Nat × Nat)) {X Y : Nat} (h : X ≤ Y) : (plan u x v L).cost X Y =
    bcost 10 (G X) (G Y) (k u x v) (fun I => (tab X I).val) (fun I => (tab Y I).val) := by
  show (if X ≤ Y then cnt (3 * D u x v + 4) (off (k u x v) (G X)) (off (k u x v) (G Y)) (fun i => (tab X (blk u x v i)).val) (fun i => (tab Y (blk u x v i)).val)
    else cnt (3 * D u x v + 4) (off (k u x v) (G Y)) (off (k u x v) (G X)) (fun i => (tab Y (blk u x v i)).val) (fun i => (tab X (blk u x v i)).val)) = _
  rw [← off_ten, ite_eq_left h]
  exact cnt_blocks 10 (k u x v) _ _ _ _ (fun I hI t ht => by show (tab X (blk u x v _)).val = _; rw [blk_off u x v I hI t ht]) (fun I hI t ht => by show (tab Y (blk u x v _)).val = _; rw [blk_off u x v I hI t ht])

/-! ### The costs as polynomials in the sizes of the blocks -/
/-- coefficient of `va r * va s` -/
def cf (G H : Nat) (p q : Nat → Nat) (r s : Nat) : Nat := sumN 10 fun I => bif Nat.beq (sy I) r then (sumN 10 fun J => bif Nat.beq (sy J) s then cc G H p q I J else 0) else 0
/-- coefficient of `tri (va r)` -/
def ct (p q : Nat → Nat) (r : Nat) : Nat := sumN 10 fun I => bif Nat.beq (sy I) r then (bif p I == q I then 1 else 0) else 0
theorem sum_sy (g f : Nat → Nat) : (sumN 10 fun I => g I * f (sy I)) = sumN 6 fun r => (sumN 10 fun I => bif Nat.beq (sy I) r then g I else 0) * f r := by
  simp only [sumN, sy, List.getD_cons_zero, List.getD_cons_succ, Nat.beq, Bool.cond_true, Bool.cond_false]
  simp only [Nat.zero_add, Nat.add_zero, Nat.add_mul]
  omega
theorem bcost_poly (u x v G H : Nat) (p q : Nat → Nat) :
    bcost 10 G H (k u x v) p q = (sumN 6 fun r => (sumN 6 fun s => cf G H p q r s * va u x v s) * va u x v r) + sumN 6 fun r => ct p q r * tri (va u x v r) := by
  have h1 : bcost 10 G H (k u x v) p q = sumN 10 fun I => (sumN 10 fun J => cc G H p q I J * va u x v (sy J)) * va u x v (sy I) + (bif p I == q I then 1 else 0) * tri (va u x v (sy I)) := by
    unfold bcost
    apply sumN_congr; intro I hI
    rw [← sum_eq I ((bif p I == q I then 1 else 0) * tri (va u x v (sy I))) 10 hI, Nat.mul_comm (sumN 10 _), ← sumN_mul, ← sumN_add]
    apply sumN_congr; intro J hJ
    unfold cc k
    by_cases g : I = J
    · subst g
      rw [Nat.beq_refl]
      cases p I == q I <;> simp
    · rw [Blocks.beq_false g]
      cases p I == q J
      · simp
      · cases K G H I J <;> simp [Nat.mul_comm]
  rw [h1, sumN_add, sum_sy (fun I => bif p I == q I then 1 else 0) fun r => tri (va u x v r), sum_sy (fun I => sumN 10 fun J => cc G H p q I J * va u x v (sy J)) (va u x v)]
  congr 1
  apply sumN_congr; intro r _
  congr 1
  rw [sumN_congr (G := fun I => bif Nat.beq (sy I) r then (sumN 6 fun s => (sumN 10 fun J => bif Nat.beq (sy J) s then cc G H p q I J else 0) * va u x v s) else 0) fun I _ => by rw [sum_sy (cc G H p q I) (va u x v)]]
  rw [sumN_congr (G := fun I => sumN 6 fun s => (bif Nat.beq (sy I) r then (sumN 10 fun J => bif Nat.beq (sy J) s then cc G H p q I J else 0) else 0) * va u x v s) fun I _ => by
    cases Nat.beq (sy I) r
    · simp [sumN]
    · rfl]
  rw [sumN_comm]
  apply sumN_congr; intro s _
  unfold cf
  rw [Nat.mul_comm, ← sumN_mul]
  apply sumN_congr; intro I _
  exact Nat.mul_comm _ _
/-- the coefficients of the products of two block sizes and of the pairs in one block -/
def co : Nat → Nat → List (List Nat) × List Nat
  | 0, 0 => ([[3, 1, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 1], [1, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0]], [5, 1, 1, 1, 1, 1])
  | 0, 1 => ([[2, 1, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 1], [1, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0]], [4, 1, 1, 1, 1, 1])
  | 0, 2 => ([[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [0, 0, 0, 0, 0, 0])
  | 0, 3 => ([[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]], [1, 0, 0, 0, 0, 0])
  | 0, 4 => ([[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0]], [1, 0, 0, 0, 0, 1])
  | 0, 5 => ([[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 1], [1, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0]], [1, 0, 0, 1, 1, 1])
  | 0, 6 => ([[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 1, 0, 0], [1, 0, 0, 1, 1, 0]], [1, 0, 0, 1, 1, 1])
  | 0, 7 => ([[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 1, 0, 0], [1, 0, 0, 1, 0, 0]], [1, 0, 0, 1, 0, 0])
  | 0, 8 => ([[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]], [1, 0, 0, 0, 0, 0])
  | 0, 9 => ([[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [1, 0, 0, 0, 0, 0])
  | 1, 1 => ([[2, 2, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 1], [1, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0]], [5, 1, 1, 1, 1, 1])
  | 1, 2 => ([[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [0, 0, 0, 0, 0, 0])
  | 1, 3 => ([[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]], [1, 0, 0, 0, 0, 0])
  | 1, 4 => ([[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0]], [1, 0, 0, 0, 0, 1])
  | 1, 5 => ([[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 1], [1, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0]], [1, 0, 0, 1, 1, 1])
  | 1, 6 => ([[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 1, 0, 0], [1, 0, 0, 1, 1, 0]], [2, 0, 0, 1, 1, 1])
  | 1, 7 => ([[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 1, 0, 0], [1, 0, 0, 1, 0, 0]], [2, 0, 0, 1, 0, 0])
  | 1, 8 => ([[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]], [2, 0, 0, 0, 0, 0])
  | 1, 9 => ([[1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [2, 0, 0, 0, 0, 0])
  | 2, 2 => ([[2, 1, 2, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 1], [1, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0]], [5, 1, 1, 1, 1, 1])
  | 2, 3 => ([[1, 1, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 1], [1, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0]], [4, 1, 1, 1, 1, 1])
  | 2, 4 => ([[1, 1, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]], [4, 1, 1, 1, 1, 0])
  | 2, 5 => ([[1, 1, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]], [4, 1, 1, 0, 0, 0])
  | 2, 6 => ([[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [3, 0, 0, 0, 0, 0])
  | 2, 7 => ([[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [3, 0, 0, 0, 0, 0])
  | 2, 8 => ([[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [3, 0, 0, 0, 0, 0])
  | 2, 9 => ([[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [2, 0, 0, 0, 0, 0])
  | 3, 3 => ([[3, 1, 3, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 1], [1, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0]], [5, 1, 1, 1, 1, 1])
  | 3, 4 => ([[3, 1, 3, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]], [5, 1, 1, 1, 1, 0])
  | 3, 5 => ([[3, 1, 3, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]], [5, 1, 1, 0, 0, 0])
  | 3, 6 => ([[1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [4, 0, 0, 0, 0, 0])
  | 3, 7 => ([[1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [4, 0, 0, 0, 0, 0])
  | 3, 8 => ([[1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [4, 0, 0, 0, 0, 0])
  | 3, 9 => ([[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [3, 0, 0, 0, 0, 0])
  | 4, 4 => ([[3, 1, 3, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0], [3, 0, 1, 0, 0, 0]], [5, 1, 1, 1, 1, 1])
  | 4, 5 => ([[3, 1, 3, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [3, 0, 1, 0, 0, 0]], [5, 1, 1, 0, 0, 1])
  | 4, 6 => ([[1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0]], [4, 0, 0, 0, 0, 1])
  | 4, 7 => ([[1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0]], [4, 0, 0, 0, 0, 0])
  | 4, 8 => ([[1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [4, 0, 0, 0, 0, 0])
  | 4, 9 => ([[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [3, 0, 0, 0, 0, 0])
  | 5, 5 => ([[3, 1, 3, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [3, 0, 1, 0, 1, 1], [3, 0, 1, 0, 0, 1], [3, 0, 1, 0, 0, 0]], [5, 1, 1, 1, 1, 1])
  | 5, 6 => ([[1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 1, 0]], [4, 0, 0, 1, 1, 1])
  | 5, 7 => ([[1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0]], [4, 0, 0, 1, 0, 0])
  | 5, 8 => ([[1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [4, 0, 0, 0, 0, 0])
  | 5, 9 => ([[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [3, 0, 0, 0, 0, 0])
  | 6, 6 => ([[2, 0, 1, 2, 2, 2], [2, 0, 0, 1, 1, 1], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0]], [5, 1, 1, 1, 1, 1])
  | 6, 7 => ([[2, 0, 1, 2, 1, 1], [2, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [5, 1, 1, 1, 0, 0])
  | 6, 8 => ([[2, 0, 1, 1, 1, 1], [2, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [5, 1, 1, 0, 0, 0])
  | 6, 9 => ([[1, 0, 1, 1, 1, 1], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [4, 1, 1, 0, 0, 0])
  | 7, 7 => ([[2, 0, 1, 2, 1, 1], [2, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0]], [5, 1, 1, 1, 1, 1])
  | 7, 8 => ([[2, 0, 1, 1, 1, 1], [2, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0]], [5, 1, 1, 0, 1, 1])
  | 7, 9 => ([[1, 0, 1, 1, 1, 1], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0]], [4, 1, 1, 0, 1, 1])
  | 8, 8 => ([[2, 0, 1, 1, 1, 1], [2, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0]], [5, 1, 1, 1, 1, 1])
  | 8, 9 => ([[1, 0, 1, 1, 1, 1], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0]], [4, 1, 1, 1, 1, 1])
  | 9, 9 => ([[3, 0, 2, 1, 1, 1], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0]], [5, 1, 1, 1, 1, 1])
  | _, _ => ([], [])
theorem cf_co : ∀ X, X < 10 → ∀ Y, Y < 10 → X ≤ Y → ∀ r, r < 6 → (∀ s, s < 6 → cf (G X) (G Y) (fun I => (tab X I).val) (fun I => (tab Y I).val) r s = ((co X Y).1.getD r []).getD s 0) ∧
    ct (fun I => (tab X I).val) (fun I => (tab Y I).val) r = (co X Y).2.getD r 0 := by decide +kernel
/-- crossings of two vertices of the types `X ≤ Y` -/
def M (u x v X Y : Nat) : Nat := (sumN 6 fun r => (sumN 6 fun s => ((co X Y).1.getD r []).getD s 0 * va u x v s) * va u x v r) + sumN 6 fun r => (co X Y).2.getD r 0 * tri (va u x v r)
theorem cost_M (u x v : Nat) (L : List (Nat × Nat)) {X Y : Nat} (h : X ≤ Y) (hY : Y < 10) : (plan u x v L).cost X Y = M u x v X Y := by
  have h' := cf_co X (by omega) Y hY h
  rw [cost_eq _ _ _ _ h, bcost_poly]
  unfold M
  congr 1
  · exact sumN_congr fun r hr => congrArg (· * _) (sumN_congr fun s hs => by rw [(h' r hr).1 s hs])
  · exact sumN_congr fun r hr => by rw [(h' r hr).2]
/-- crossings of two vertices with the same edges -/
def cS (u x v : Nat) : Nat := 3 * tri (D u x v) + 4 * D u x v + 1
/-- the pairs in the three blocks with `u`, `x + 1` and `v` vertices whose first vertex is in the first one, or whose second vertex is in the last one -/
def pu (u x v : Nat) : Nat := tri u + u * (x + v + 1)
def pv (u x v : Nat) : Nat := tri v + v * (u + x + 1)
/-! the costs -/
theorem M_val0 (u x v : Nat) : (M u x v 0 0 = cS u x v) ∧ (M u x v 0 1 + (1) = cS u x v) ∧ (M u x v 0 2 = 0) ∧ (M u x v 0 3 = D u x v) ∧ (M u x v 0 4 = D u x v + pv u x v) ∧ (M u x v 0 5 = D u x v + tri (D u x v)) ∧ (M u x v 0 6 = D u x v + tri (D u x v)) ∧ (M u x v 0 7 = D u x v + pu u x v) ∧ (M u x v 0 8 = D u x v) ∧ (M u x v 0 9 = 0) := by
  have hu := tri_two u
  have hv := tri_two v
  have hx := tri_two x
  simp only [M, sumN, co, va, cS, D, pu, pv, List.getD_cons_zero, List.getD_cons_succ, tri_one, tri_add, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero, Nat.mul_one, Nat.mul_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
theorem M_val1 (u x v : Nat) : (M u x v 1 1 = cS u x v) ∧ (M u x v 1 2 = 0) ∧ (M u x v 1 3 = D u x v) ∧ (M u x v 1 4 = D u x v + pv u x v) ∧ (M u x v 1 5 = D u x v + tri (D u x v)) ∧ (M u x v 1 6 = D u x v + tri (D u x v)) ∧ (M u x v 1 7 = D u x v + pu u x v) ∧ (M u x v 1 8 = D u x v) ∧ (M u x v 1 9 = 1) := by
  have hu := tri_two u
  have hv := tri_two v
  have hx := tri_two x
  simp only [M, sumN, co, va, cS, D, pu, pv, List.getD_cons_zero, List.getD_cons_succ, tri_one, tri_add, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero, Nat.mul_one, Nat.mul_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
theorem M_val2 (u x v : Nat) : (M u x v 2 2 = cS u x v) ∧ (M u x v 2 3 + (1 + D u x v) = cS u x v) ∧ (M u x v 2 4 + (1 + D u x v + pv u x v) = cS u x v) ∧ (M u x v 2 5 + (1 + D u x v + tri (D u x v)) = cS u x v) ∧ (M u x v 2 6 = 0) ∧ (M u x v 2 7 = 0) ∧ (M u x v 2 8 = 0) ∧ (M u x v 2 9 = 0) := by
  have hu := tri_two u
  have hv := tri_two v
  have hx := tri_two x
  simp only [M, sumN, co, va, cS, D, pv, List.getD_cons_zero, List.getD_cons_succ, tri_one, tri_add, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero, Nat.mul_one, Nat.mul_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
theorem M_val3 (u x v : Nat) : (M u x v 3 3 = cS u x v) ∧ (M u x v 3 4 + (pv u x v) = cS u x v) ∧ (M u x v 3 5 + (tri (D u x v)) = cS u x v) ∧ (M u x v 3 6 = 1) ∧ (M u x v 3 7 = 1) ∧ (M u x v 3 8 = 1) ∧ (M u x v 3 9 = 0) := by
  have hu := tri_two u
  have hv := tri_two v
  have hx := tri_two x
  simp only [M, sumN, co, va, cS, D, pv, List.getD_cons_zero, List.getD_cons_succ, tri_one, tri_add, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero, Nat.mul_one, Nat.mul_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
theorem M_val4 (u x v : Nat) : (M u x v 4 4 = cS u x v + 2 * (v + tri v)) ∧ (M u x v 4 5 + (tri (D u x v)) = cS u x v + pv u x v + 2 * (v + tri v)) ∧ (M u x v 4 6 = 1 + pv u x v) ∧ (M u x v 4 7 = 1 + u * v) ∧ (M u x v 4 8 = 1) ∧ (M u x v 4 9 = 0) := by
  have hu := tri_two u
  have hv := tri_two v
  have hx := tri_two x
  simp only [M, sumN, co, va, cS, D, pv, List.getD_cons_zero, List.getD_cons_succ, tri_one, tri_add, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero, Nat.mul_one, Nat.mul_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
theorem M_val5 (u x v : Nat) : (M u x v 5 5 = cS u x v + 2 * D u x v + 2 * tri (D u x v)) ∧ (M u x v 5 6 = 1 + tri (D u x v)) ∧ (M u x v 5 7 = 1 + pu u x v) ∧ (M u x v 5 8 = 1) ∧ (M u x v 5 9 = 0) := by
  have hu := tri_two u
  have hv := tri_two v
  have hx := tri_two x
  simp only [M, sumN, co, va, cS, D, pu, List.getD_cons_zero, List.getD_cons_succ, tri_one, tri_add, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero, Nat.mul_one, Nat.mul_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind
theorem M_val6 (u x v : Nat) : (M u x v 6 6 = cS u x v + 2 * D u x v + 2 * tri (D u x v)) ∧ (M u x v 6 7 + (tri (D u x v)) = cS u x v + pu u x v + 2 * (u + tri u)) ∧ (M u x v 6 8 + (tri (D u x v)) = cS u x v) ∧ (M u x v 6 9 + (1 + D u x v + tri (D u x v)) = cS u x v) := by
  have hu := tri_two u
  have hv := tri_two v
  have hx := tri_two x
  simp only [M, sumN, co, va, cS, D, pu, List.getD_cons_zero, List.getD_cons_succ, tri_one, tri_add, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero, Nat.mul_one, Nat.mul_zero]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
theorem M_val7 (u x v : Nat) : (M u x v 7 7 = cS u x v + 2 * (u + tri u)) ∧ (M u x v 7 8 + (pu u x v) = cS u x v) ∧ (M u x v 7 9 + (1 + D u x v + pu u x v) = cS u x v) := by
  have hu := tri_two u
  have hv := tri_two v
  have hx := tri_two x
  simp only [M, sumN, co, va, cS, D, pu, List.getD_cons_zero, List.getD_cons_succ, tri_one, tri_add, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero, Nat.mul_one, Nat.mul_zero]
  refine ⟨?_, ?_, ?_⟩ <;> grind
theorem M_val8 (u x v : Nat) : (M u x v 8 8 = cS u x v) ∧ (M u x v 8 9 + (1 + D u x v) = cS u x v) := by
  have hu := tri_two u
  have hv := tri_two v
  have hx := tri_two x
  simp only [M, sumN, co, va, cS, D, List.getD_cons_zero, List.getD_cons_succ, tri_one, tri_add, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero, Nat.mul_one, Nat.mul_zero]
  refine ⟨?_, ?_⟩ <;> grind
theorem M_val9 (u x v : Nat) : (M u x v 9 9 = cS u x v) := by
  have hu := tri_two u
  have hv := tri_two v
  have hx := tri_two x
  simp only [M, sumN, co, va, cS, D, List.getD_cons_zero, List.getD_cons_succ, tri_one, tri_add, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero, Nat.mul_one, Nat.mul_zero]
  grind
/-! the same as integers -/
theorem M_int0 (u x v : Nat) : (M u x v 0 0 : Int) = cS u x v ∧ (M u x v 0 1 : Int) = cS u x v - 1 ∧ (M u x v 0 2 : Int) = 0 ∧ (M u x v 0 3 : Int) = D u x v ∧ (M u x v 0 4 : Int) = D u x v + pv u x v ∧ (M u x v 0 5 : Int) = D u x v + tri (D u x v) ∧ (M u x v 0 6 : Int) = D u x v + tri (D u x v) ∧ (M u x v 0 7 : Int) = D u x v + pu u x v ∧ (M u x v 0 8 : Int) = D u x v ∧ (M u x v 0 9 : Int) = 0 := by
  have h := M_val0 u x v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
theorem M_int1 (u x v : Nat) : (M u x v 1 1 : Int) = cS u x v ∧ (M u x v 1 2 : Int) = 0 ∧ (M u x v 1 3 : Int) = D u x v ∧ (M u x v 1 4 : Int) = D u x v + pv u x v ∧ (M u x v 1 5 : Int) = D u x v + tri (D u x v) ∧ (M u x v 1 6 : Int) = D u x v + tri (D u x v) ∧ (M u x v 1 7 : Int) = D u x v + pu u x v ∧ (M u x v 1 8 : Int) = D u x v ∧ (M u x v 1 9 : Int) = 1 := by
  have h := M_val1 u x v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
theorem M_int2 (u x v : Nat) : (M u x v 2 2 : Int) = cS u x v ∧ (M u x v 2 3 : Int) = cS u x v - 1 - D u x v ∧ (M u x v 2 4 : Int) = cS u x v - 1 - D u x v - pv u x v ∧ (M u x v 2 5 : Int) = cS u x v - 1 - D u x v - tri (D u x v) ∧ (M u x v 2 6 : Int) = 0 ∧ (M u x v 2 7 : Int) = 0 ∧ (M u x v 2 8 : Int) = 0 ∧ (M u x v 2 9 : Int) = 0 := by
  have h := M_val2 u x v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
theorem M_int3 (u x v : Nat) : (M u x v 3 3 : Int) = cS u x v ∧ (M u x v 3 4 : Int) = cS u x v - pv u x v ∧ (M u x v 3 5 : Int) = cS u x v - tri (D u x v) ∧ (M u x v 3 6 : Int) = 1 ∧ (M u x v 3 7 : Int) = 1 ∧ (M u x v 3 8 : Int) = 1 ∧ (M u x v 3 9 : Int) = 0 := by
  have h := M_val3 u x v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
theorem M_int4 (u x v : Nat) : (M u x v 4 4 : Int) = cS u x v + 2 * (v + tri v) ∧ (M u x v 4 5 : Int) = cS u x v - tri (D u x v) + pv u x v + 2 * (v + tri v) ∧ (M u x v 4 6 : Int) = 1 + pv u x v ∧ (M u x v 4 7 : Int) = 1 + u * v ∧ (M u x v 4 8 : Int) = 1 ∧ (M u x v 4 9 : Int) = 0 := by
  have h := M_val4 u x v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
theorem M_int5 (u x v : Nat) : (M u x v 5 5 : Int) = cS u x v + 2 * D u x v + 2 * tri (D u x v) ∧ (M u x v 5 6 : Int) = 1 + tri (D u x v) ∧ (M u x v 5 7 : Int) = 1 + pu u x v ∧ (M u x v 5 8 : Int) = 1 ∧ (M u x v 5 9 : Int) = 0 := by
  have h := M_val5 u x v
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
theorem M_int6 (u x v : Nat) : (M u x v 6 6 : Int) = cS u x v + 2 * D u x v + 2 * tri (D u x v) ∧ (M u x v 6 7 : Int) = cS u x v - tri (D u x v) + pu u x v + 2 * (u + tri u) ∧ (M u x v 6 8 : Int) = cS u x v - tri (D u x v) ∧ (M u x v 6 9 : Int) = cS u x v - 1 - D u x v - tri (D u x v) := by
  have h := M_val6 u x v
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
theorem M_int7 (u x v : Nat) : (M u x v 7 7 : Int) = cS u x v + 2 * (u + tri u) ∧ (M u x v 7 8 : Int) = cS u x v - pu u x v ∧ (M u x v 7 9 : Int) = cS u x v - 1 - D u x v - pu u x v := by
  have h := M_val7 u x v
  refine ⟨?_, ?_, ?_⟩ <;> omega
theorem M_int8 (u x v : Nat) : (M u x v 8 8 : Int) = cS u x v ∧ (M u x v 8 9 : Int) = cS u x v - 1 - D u x v := by
  have h := M_val8 u x v
  refine ⟨?_, ?_⟩ <;> omega
theorem M_int9 (u x v : Nat) : (M u x v 9 9 : Int) = cS u x v := by
  have h := M_val9 u x v
  omega
theorem M_int (u x v : Nat) : ((M u x v 0 0 : Int) = cS u x v ∧ (M u x v 0 1 : Int) = cS u x v - 1 ∧ (M u x v 0 2 : Int) = 0 ∧ (M u x v 0 3 : Int) = D u x v ∧ (M u x v 0 4 : Int) = D u x v + pv u x v ∧ (M u x v 0 5 : Int) = D u x v + tri (D u x v) ∧ (M u x v 0 6 : Int) = D u x v + tri (D u x v) ∧ (M u x v 0 7 : Int) = D u x v + pu u x v ∧ (M u x v 0 8 : Int) = D u x v ∧ (M u x v 0 9 : Int) = 0) ∧ ((M u x v 1 1 : Int) = cS u x v ∧ (M u x v 1 2 : Int) = 0 ∧ (M u x v 1 3 : Int) = D u x v ∧ (M u x v 1 4 : Int) = D u x v + pv u x v ∧ (M u x v 1 5 : Int) = D u x v + tri (D u x v) ∧ (M u x v 1 6 : Int) = D u x v + tri (D u x v) ∧ (M u x v 1 7 : Int) = D u x v + pu u x v ∧ (M u x v 1 8 : Int) = D u x v ∧ (M u x v 1 9 : Int) = 1) ∧ ((M u x v 2 2 : Int) = cS u x v ∧ (M u x v 2 3 : Int) = cS u x v - 1 - D u x v ∧ (M u x v 2 4 : Int) = cS u x v - 1 - D u x v - pv u x v ∧ (M u x v 2 5 : Int) = cS u x v - 1 - D u x v - tri (D u x v) ∧ (M u x v 2 6 : Int) = 0 ∧ (M u x v 2 7 : Int) = 0 ∧ (M u x v 2 8 : Int) = 0 ∧ (M u x v 2 9 : Int) = 0) ∧ ((M u x v 3 3 : Int) = cS u x v ∧ (M u x v 3 4 : Int) = cS u x v - pv u x v ∧ (M u x v 3 5 : Int) = cS u x v - tri (D u x v) ∧ (M u x v 3 6 : Int) = 1 ∧ (M u x v 3 7 : Int) = 1 ∧ (M u x v 3 8 : Int) = 1 ∧ (M u x v 3 9 : Int) = 0) ∧ ((M u x v 4 4 : Int) = cS u x v + 2 * (v + tri v) ∧ (M u x v 4 5 : Int) = cS u x v - tri (D u x v) + pv u x v + 2 * (v + tri v) ∧ (M u x v 4 6 : Int) = 1 + pv u x v ∧ (M u x v 4 7 : Int) = 1 + u * v ∧ (M u x v 4 8 : Int) = 1 ∧ (M u x v 4 9 : Int) = 0) ∧ ((M u x v 5 5 : Int) = cS u x v + 2 * D u x v + 2 * tri (D u x v) ∧ (M u x v 5 6 : Int) = 1 + tri (D u x v) ∧ (M u x v 5 7 : Int) = 1 + pu u x v ∧ (M u x v 5 8 : Int) = 1 ∧ (M u x v 5 9 : Int) = 0) ∧ ((M u x v 6 6 : Int) = cS u x v + 2 * D u x v + 2 * tri (D u x v) ∧ (M u x v 6 7 : Int) = cS u x v - tri (D u x v) + pu u x v + 2 * (u + tri u) ∧ (M u x v 6 8 : Int) = cS u x v - tri (D u x v) ∧ (M u x v 6 9 : Int) = cS u x v - 1 - D u x v - tri (D u x v)) ∧ ((M u x v 7 7 : Int) = cS u x v + 2 * (u + tri u) ∧ (M u x v 7 8 : Int) = cS u x v - pu u x v ∧ (M u x v 7 9 : Int) = cS u x v - 1 - D u x v - pu u x v) ∧ ((M u x v 8 8 : Int) = cS u x v ∧ (M u x v 8 9 : Int) = cS u x v - 1 - D u x v) ∧ ((M u x v 9 9 : Int) = cS u x v) := ⟨M_int0 u x v, M_int1 u x v, M_int2 u x v, M_int3 u x v, M_int4 u x v, M_int5 u x v, M_int6 u x v, M_int7 u x v, M_int8 u x v, M_int9 u x v⟩

/-! ### The number of crossings -/
theorem plan_length (u x v x0 x1 x2 x3 x8 x9 : Nat) : (plan u x v (mult x0 x1 x2 x3 x8 x9)).W.length = x0 + x1 + x2 + x3 + 4 + x8 + x9 := by
  show (spread _).length = _
  rw [spread_length]
  simp only [mult, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
theorem plan_ok (u x v x0 x1 x2 x3 x8 x9 : Nat) : (plan u x v (mult x0 x1 x2 x3 x8 x9)).Ok where
  pos := by rw [plan_length]; omega
  lt y hy := by
    have h := mem_spread hy
    simp only [mult, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    show y < 10
    omega
  mono y hy z hzy := by
    have key : ∀ y, y < 10 → ∀ z, z < y → G z ≤ G y := by decide
    exact off_le (k u x v) (key y hy z hzy)
/-- the number of crossings in terms of the multiplicities of the types -/
theorem crossings_mult (u x v x0 x1 x2 x3 x8 x9 : Nat) :
    2 * (crossings ((plan u x v (mult x0 x1 x2 x3 x8 x9)).drawing (x0 + x1 + x2 + x3 + 4 + x8 + x9)) : Int) =
    cS u x v * ((x0 * x0 - x0) + 2 * (x0 * x1) + (x1 * x1 - x1) + (x2 * x2 - x2) + 2 * (x2 * x3) + 2 * x2 + 2 * x2 + (x3 * x3 - x3) + 2 * x3 + 2 * x3 + 2 + 2 + 2 * x8 + 2 * x9 + 2 * x8 + 2 * x9 + (x8 * x8 - x8) + 2 * (x8 * x9) + (x9 * x9 - x9)) + (-2 * (x0 * x1) + 2 * (x1 * x9) - 2 * (x2 * x3) - 2 * x2 - 2 * x2 + 2 * x3 + 2 * x3 + 2 * (x3 * x8) + 2 + 2 + 2 * x8 + 2 + 2 + 2 * x8 - 2 * x9 - 2 * x9 - 2 * (x8 * x9)) + D u x v * (2 * (x0 * x3) + 2 * x0 + 2 * x0 + 2 * x0 + 2 * x0 + 2 * (x0 * x8) + 2 * (x1 * x3) + 2 * x1 + 2 * x1 + 2 * x1 + 2 * x1 + 2 * (x1 * x8) - 2 * (x2 * x3) - 2 * x2 - 2 * x2 - 2 * x9 - 2 * x9 - 2 * (x8 * x9)) + pv u x v * (2 * x0 + 2 * x1 - 2 * x2 - 2 * x3 + 2 + 2) + tri (D u x v) * (2 * x0 + 2 * x0 + 2 * x1 + 2 * x1 - 2 * x2 - 2 * x3 - 2 + 2 - 2 - 2 * x8 - 2 * x9) + pu u x v * (2 * x0 + 2 * x1 + 2 + 2 - 2 * x8 - 2 * x9) + (v + tri v) * (4) + u * v * (2) + (u + tri u) * (4) := by
  have h1 := Plan.crossings_eq (P := plan u x v (mult x0 x1 x2 x3 x8 x9)) (Nat.succ_pos _) (plan_ok u x v x0 x1 x2 x3 x8 x9)
  have h2 := dsum_eq_pairs (plan u x v (mult x0 x1 x2 x3 x8 x9)).Co (fun x y => by unfold Plan.Co; rw [Plan.cost_symm]) (plan u x v (mult x0 x1 x2 x3 x8 x9)).W
  rw [← h1, plan_length] at h2
  have e1 : ∀ X Y : Nat, X ≤ Y → Y < 10 → (plan u x v (mult x0 x1 x2 x3 x8 x9)).Co X Y = (M u x v X Y : Int) := fun X Y h hY => congrArg Int.ofNat (cost_M u x v _ h hY)
  have e2 : ∀ X Y : Nat, (plan u x v (mult x0 x1 x2 x3 x8 x9)).Co X Y = (plan u x v (mult x0 x1 x2 x3 x8 x9)).Co Y X := fun X Y => by unfold Plan.Co; rw [Plan.cost_symm]
  have h3 : dsum (plan u x v (mult x0 x1 x2 x3 x8 x9)).Co (plan u x v (mult x0 x1 x2 x3 x8 x9)).W = dsum (plan u x v (mult x0 x1 x2 x3 x8 x9)).Co (spread (mult x0 x1 x2 x3 x8 x9)) := rfl
  have h4 : lsum (fun a => (plan u x v (mult x0 x1 x2 x3 x8 x9)).Co a a) (plan u x v (mult x0 x1 x2 x3 x8 x9)).W = lsum (fun a => (plan u x v (mult x0 x1 x2 x3 x8 x9)).Co a a) (spread (mult x0 x1 x2 x3 x8 x9)) := rfl
  rw [h3, h4, dsum_spread, lsum_spread] at h2
  generalize crossings ((plan u x v (mult x0 x1 x2 x3 x8 x9)).drawing (x0 + x1 + x2 + x3 + 4 + x8 + x9)) = Z at *
  generalize (plan u x v (mult x0 x1 x2 x3 x8 x9)).Co = F at *
  clear h1 h3 h4
  simp only [mult, lsum] at h2
  rw [e2 1 0, e2 2 0, e2 2 1, e2 3 0, e2 3 1, e2 3 2, e2 4 0, e2 4 1, e2 4 2, e2 4 3, e2 5 0, e2 5 1, e2 5 2, e2 5 3, e2 5 4, e2 6 0, e2 6 1, e2 6 2, e2 6 3, e2 6 4, e2 6 5, e2 7 0, e2 7 1, e2 7 2, e2 7 3, e2 7 4, e2 7 5, e2 7 6, e2 8 0, e2 8 1, e2 8 2, e2 8 3, e2 8 4, e2 8 5, e2 8 6, e2 8 7, e2 9 0, e2 9 1, e2 9 2, e2 9 3, e2 9 4, e2 9 5, e2 9 6, e2 9 7, e2 9 8,
    e1 0 0 (by decide) (by decide), e1 0 1 (by decide) (by decide), e1 0 2 (by decide) (by decide), e1 0 3 (by decide) (by decide), e1 0 4 (by decide) (by decide), e1 0 5 (by decide) (by decide), e1 0 6 (by decide) (by decide), e1 0 7 (by decide) (by decide), e1 0 8 (by decide) (by decide), e1 0 9 (by decide) (by decide), e1 1 1 (by decide) (by decide), e1 1 2 (by decide) (by decide), e1 1 3 (by decide) (by decide), e1 1 4 (by decide) (by decide), e1 1 5 (by decide) (by decide), e1 1 6 (by decide) (by decide), e1 1 7 (by decide) (by decide), e1 1 8 (by decide) (by decide), e1 1 9 (by decide) (by decide), e1 2 2 (by decide) (by decide), e1 2 3 (by decide) (by decide), e1 2 4 (by decide) (by decide), e1 2 5 (by decide) (by decide), e1 2 6 (by decide) (by decide), e1 2 7 (by decide) (by decide), e1 2 8 (by decide) (by decide), e1 2 9 (by decide) (by decide), e1 3 3 (by decide) (by decide), e1 3 4 (by decide) (by decide), e1 3 5 (by decide) (by decide), e1 3 6 (by decide) (by decide), e1 3 7 (by decide) (by decide), e1 3 8 (by decide) (by decide), e1 3 9 (by decide) (by decide), e1 4 4 (by decide) (by decide), e1 4 5 (by decide) (by decide), e1 4 6 (by decide) (by decide), e1 4 7 (by decide) (by decide), e1 4 8 (by decide) (by decide), e1 4 9 (by decide) (by decide), e1 5 5 (by decide) (by decide), e1 5 6 (by decide) (by decide), e1 5 7 (by decide) (by decide), e1 5 8 (by decide) (by decide), e1 5 9 (by decide) (by decide), e1 6 6 (by decide) (by decide), e1 6 7 (by decide) (by decide), e1 6 8 (by decide) (by decide), e1 6 9 (by decide) (by decide), e1 7 7 (by decide) (by decide), e1 7 8 (by decide) (by decide), e1 7 9 (by decide) (by decide), e1 8 8 (by decide) (by decide), e1 8 9 (by decide) (by decide), e1 9 9 (by decide) (by decide)] at h2
  obtain ⟨⟨n00, n01, n02, n03, n04, n05, n06, n07, n08, n09⟩, ⟨n11, n12, n13, n14, n15, n16, n17, n18, n19⟩, ⟨n22, n23, n24, n25, n26, n27, n28, n29⟩, ⟨n33, n34, n35, n36, n37, n38, n39⟩, ⟨n44, n45, n46, n47, n48, n49⟩, ⟨n55, n56, n57, n58, n59⟩, ⟨n66, n67, n68, n69⟩, ⟨n77, n78, n79⟩, ⟨n88, n89⟩, n99⟩ := M_int u x v
  rw [n00, n01, n02, n03, n04, n05, n06, n07, n08, n09, n11, n12, n13, n14, n15, n16, n17, n18, n19, n22, n23, n24, n25, n26, n27, n28, n29, n33, n34, n35, n36, n37, n38, n39, n44, n45, n46, n47, n48, n49, n55, n56, n57, n58, n59, n66, n67, n68, n69, n77, n78, n79, n88, n89, n99] at h2
  clear n00 n01 n02 n03 n04 n05 n06 n07 n08 n09 n11 n12 n13 n14 n15 n16 n17 n18 n19 n22 n23 n24 n25 n26 n27 n28 n29 n33 n34 n35 n36 n37 n38 n39 n44 n45 n46 n47 n48 n49 n55 n56 n57 n58 n59 n66 n67 n68 n69 n77 n78 n79 n88 n89 n99 e1 e2
  push_cast at h2 ⊢
  generalize (cS u x v : Int) = c at *
  generalize (tri (D u x v) : Int) = t at *
  generalize (D u x v : Int) = d at *
  generalize (pu u x v : Int) = pu at *
  generalize (pv u x v : Int) = pv at *
  generalize (tri u : Int) = tu at *
  generalize (tri v : Int) = tv at *
  grind

/-- **The drawings** with classes of the sizes `Y0`, `Y1`, `Y2`; here `tri y = y (y - 1) / 2` -/
theorem exists_drawing {n : Nat} (u x v Y0 Y1 Y2 k l N : Nat) (hn : n = Y0 + Y1 + Y2) (hN : N ≤ Y0) (k2 : 2 ≤ k) (hk : k ≤ Y2) (l2 : 2 ≤ l) (hl : l ≤ Y1) :
    ∃ Z : BookDrawing (3 * D u x v + 4) n 3, (crossings Z : Int) = cS u x v * (tri Y0 + tri Y1 + tri Y2) - (D u x v + 1) * (l * (Y1 - l) + k * (Y2 - k)) + D u x v * (Y0 * (k + l)) + k * l - N * (Y0 - N - Y2 + k)
      + ((2 * tri (D u x v) + pu u x v + pv u x v) * Y0 - (tri (D u x v) + pv u x v) * Y1 - (tri (D u x v) + pu u x v) * Y2 + 3 * tri (D u x v) + 4 * pu u x v + 4 * pv u x v + u * v)
      + 2 * (u + tri u) + 2 * (v + tri v) := by
  obtain ⟨x0, rfl⟩ : ∃ x0, Y0 = x0 + N := ⟨Y0 - N, by omega⟩
  obtain ⟨x3, rfl⟩ : ∃ x3, l = x3 + 2 := ⟨l - 2, by omega⟩
  obtain ⟨x2, rfl⟩ : ∃ x2, Y1 = x2 + (x3 + 2) := ⟨Y1 - (x3 + 2), by omega⟩
  obtain ⟨x8, rfl⟩ : ∃ x8, k = x8 + 2 := ⟨k - 2, by omega⟩
  obtain ⟨x9, rfl⟩ : ∃ x9, Y2 = x9 + (x8 + 2) := ⟨Y2 - (x8 + 2), by omega⟩
  obtain rfl : n = x0 + N + x2 + x3 + 4 + x8 + x9 := by omega
  have key := crossings_mult u x v x0 N x2 x3 x8 x9
  refine ⟨(plan u x v (mult x0 N x2 x3 x8 x9)).drawing (x0 + N + x2 + x3 + 4 + x8 + x9), ?_⟩
  generalize crossings ((plan u x v (mult x0 N x2 x3 x8 x9)).drawing (x0 + N + x2 + x3 + 4 + x8 + x9)) = X at *
  have t3 := Family.tri_int (x0 + N)
  have t4 := Family.tri_int (x2 + (x3 + 2))
  have t5 := Family.tri_int (x9 + (x8 + 2))
  clear hn hN k2 hk l2 hl
  push_cast at key t3 t4 t5 ⊢
  generalize (tri (x0 + N) : Int) = r0 at *
  generalize (tri (x2 + (x3 + 2)) : Int) = r1 at *
  generalize (tri (x9 + (x8 + 2)) : Int) = r2 at *
  generalize (cS u x v : Int) = c at *
  generalize (tri (D u x v) : Int) = t at *
  generalize (D u x v : Int) = d at *
  generalize (pu u x v : Int) = pu at *
  generalize (pv u x v : Int) = pv at *
  generalize (tri u : Int) = tu at *
  generalize (tri v : Int) = tv at *
  have g : ∀ u v : Int, 2 * u = 2 * v → u = v := by intros; omega
  apply g
  have w : 2 * (c * (r0 + r1 + r2)) = c * (2 * r0 + 2 * r1 + 2 * r2) := by grind
  rw [t3, t4, t5] at w
  rw [key]
  generalize c * (r0 + r1 + r2) = W at *
  clear key g t3 t4 t5
  grind
end BookCrossing.Ratio.Stairs
