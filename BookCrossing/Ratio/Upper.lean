import BookCrossing.Check.Blocks
/-!
# Drawings of `K_{m,n}` for `m = 3 a + 1` with three parameters

The first part is divided into eight blocks with `d, 1, 1, z, e, 1, d, 1` vertices, where `d = z + e = a - 1`. The second part has vertices of six types with the multiplicities
`A - 1, 1, A + ty - l, l, k, A + tx - k`. For `z = 0` these are the drawings from `One/Upper.lean`. The `z` edges between the fourth block and the only vertex of the second type
save `k z - (1 + tx) z (z + 1) / 2` further crossings.
-/
namespace BookCrossing.Ratio
open BookCrossing BookCrossing.Check BookCrossing.Num BookCrossing.Blocks

/-- kind of a block: `0` for one vertex, `1` for `d`, `2` for `z` and `3` for `e` vertices -/
def sy (I : Nat) : Nat := [1, 0, 0, 2, 3, 0, 1, 0].getD I 0
def va (z e s : Nat) : Nat := [1, z + e, z, e].getD s 1
/-- sizes of the blocks -/
def k (z e I : Nat) : Nat := va z e (sy I)
/-- block of a vertex -/
def blk (z e i : Nat) : Nat := if i < z + e then 0 else if i < z + e + 1 then 1 else if i < z + e + 2 then 2 else if i < 2 * z + e + 2 then 3 else if i < 2 * (z + e) + 2 then 4 else
  if i < 2 * (z + e) + 3 then 5 else if i < 3 * (z + e) + 3 then 6 else 7
/-- the gap of a type: number of blocks before it -/
def G (x : Nat) : Nat := [2, 2, 6, 6, 7, 7].getD x 7
/-- page of the edges of a type to a block -/
def tab (x I : Nat) : Fin 3 := ([[1, 0, 2, 2, 2, 2, 0, 1], [1, 0, 1, 1, 2, 2, 0, 1], [2, 2, 0, 0, 0, 1, 1, 2], [2, 0, 0, 0, 0, 1, 1, 2], [0, 0, 0, 1, 1, 1, 2, 2], [0, 0, 1, 1, 1, 1, 2, 2]].getD x []).getD I 0
/-- the second part: the types with their multiplicities -/
def mult (x0 x2 x3 x4 x5 : Nat) : List (Nat × Nat) := [(0, x0), (1, 1), (2, x2), (3, x3), (4, x4), (5, x5)]
def plan (z e : Nat) (L : List (Nat × Nat)) : Plan (3 * (z + e) + 4) where
  c := 6
  gap x := off (k z e) (G x)
  pg x i := tab x (blk z e i)
  W := spread L

theorem off_eight (z e : Nat) : off (k z e) 8 = 3 * (z + e) + 4 := by
  simp [off, sumN, k, va, sy]; omega
theorem blk_off (z e : Nat) : ∀ I, I < 8 → ∀ t, t < k z e I → blk z e (off (k z e) I + t) = I := by
  intro I hI t ht
  rcases (by omega : I = 0 ∨ I = 1 ∨ I = 2 ∨ I = 3 ∨ I = 4 ∨ I = 5 ∨ I = 6 ∨ I = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [off, sumN, k, va, sy] at ht ⊢ <;> unfold blk <;> (repeat' split) <;> omega
theorem cost_eq (z e : Nat) (L : List (Nat × Nat)) (x y : Nat) : (plan z e L).cost x y =
    if x ≤ y then bcost 8 (G x) (G y) (k z e) (fun I => (tab x I).val) (fun I => (tab y I).val) else bcost 8 (G y) (G x) (k z e) (fun I => (tab y I).val) (fun I => (tab x I).val) := by
  have h : ∀ x y, cnt (off (k z e) 8) (off (k z e) (G x)) (off (k z e) (G y)) (fun i => (tab x (blk z e i)).val) (fun i => (tab y (blk z e i)).val) =
      bcost 8 (G x) (G y) (k z e) (fun I => (tab x I).val) (fun I => (tab y I).val) := fun x y =>
    cnt_blocks 8 (k z e) _ _ _ _ (fun I hI t ht => by show (tab x (blk z e _)).val = _; rw [blk_off z e I hI t ht]) (fun I hI t ht => by show (tab y (blk z e _)).val = _; rw [blk_off z e I hI t ht])
  show (if x ≤ y then cnt (3 * (z + e) + 4) (off (k z e) (G x)) (off (k z e) (G y)) (fun i => (tab x (blk z e i)).val) (fun i => (tab y (blk z e i)).val)
    else cnt (3 * (z + e) + 4) (off (k z e) (G y)) (off (k z e) (G x)) (fun i => (tab y (blk z e i)).val) (fun i => (tab x (blk z e i)).val)) = _
  rw [← off_eight]
  split
  · exact h x y
  · exact h y x

/-! ### The costs as polynomials in `z` and `e` -/
/-- pairs of different blocks whose edges cross -/
def cc (G H : Nat) (p q : Nat → Nat) (I J : Nat) : Nat := bif p I == q J then (bif Nat.beq I J then 0 else bif K G H I J then 1 else 0) else 0
/-- coefficient of `va r * va s` -/
def cf (G H : Nat) (p q : Nat → Nat) (r s : Nat) : Nat := sumN 8 fun I => bif Nat.beq (sy I) r then (sumN 8 fun J => bif Nat.beq (sy J) s then cc G H p q I J else 0) else 0
/-- coefficient of `tri (va r)` -/
def ct (p q : Nat → Nat) (r : Nat) : Nat := sumN 8 fun I => bif Nat.beq (sy I) r then (bif p I == q I then 1 else 0) else 0
theorem sum_sy (g f : Nat → Nat) : (sumN 8 fun I => g I * f (sy I)) = sumN 4 fun r => (sumN 8 fun I => bif Nat.beq (sy I) r then g I else 0) * f r := by
  simp only [sumN, sy, List.getD_cons_zero, List.getD_cons_succ, Nat.beq, Bool.cond_true, Bool.cond_false]
  simp only [Nat.zero_add, Nat.add_zero, Nat.add_mul]
  omega
theorem sum_eq (I : Nat) (c : Nat) : ∀ n, I < n → (sumN n fun J => bif Nat.beq I J then c else 0) = c
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    show (sumN n fun J => bif Nat.beq I J then c else 0) + (bif Nat.beq I n then c else 0) = c
    by_cases g : I = n
    · subst g
      rw [Nat.beq_refl, sumN_congr (G := fun _ => 0) fun J hJ => by rw [Blocks.beq_false (by omega)]; rfl, sumN_zero]; simp
    · rw [Blocks.beq_false g, sum_eq I c n (by omega)]; rfl
theorem bcost_poly (z e G H : Nat) (p q : Nat → Nat) :
    bcost 8 G H (k z e) p q = (sumN 4 fun r => (sumN 4 fun s => cf G H p q r s * va z e s) * va z e r) + sumN 4 fun r => ct p q r * tri (va z e r) := by
  have h1 : bcost 8 G H (k z e) p q = sumN 8 fun I => (sumN 8 fun J => cc G H p q I J * va z e (sy J)) * va z e (sy I) + (bif p I == q I then 1 else 0) * tri (va z e (sy I)) := by
    unfold bcost
    apply sumN_congr; intro I hI
    rw [← sum_eq I ((bif p I == q I then 1 else 0) * tri (va z e (sy I))) 8 hI, Nat.mul_comm (sumN 8 _), ← sumN_mul, ← sumN_add]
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
  rw [h1, sumN_add, sum_sy (fun I => bif p I == q I then 1 else 0) fun r => tri (va z e r), sum_sy (fun I => sumN 8 fun J => cc G H p q I J * va z e (sy J)) (va z e)]
  congr 1
  apply sumN_congr; intro r _
  congr 1
  rw [sumN_congr (G := fun I => bif Nat.beq (sy I) r then (sumN 4 fun s => (sumN 8 fun J => bif Nat.beq (sy J) s then cc G H p q I J else 0) * va z e s) else 0) fun I _ => by rw [sum_sy (cc G H p q I) (va z e)]]
  rw [sumN_congr (G := fun I => sumN 4 fun s => (bif Nat.beq (sy I) r then (sumN 8 fun J => bif Nat.beq (sy J) s then cc G H p q I J else 0) else 0) * va z e s) fun I _ => by
    cases Nat.beq (sy I) r
    · simp [sumN]
    · rfl]
  rw [sumN_comm]
  apply sumN_congr; intro s _
  unfold cf
  rw [Nat.mul_comm, ← sumN_mul]
  apply sumN_congr; intro I _
  exact Nat.mul_comm _ _
/-- the coefficients of the products -/
def co (x y r s : Nat) : Nat := (((([[[[1, 1, 1, 1], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 0, 0]], [[1, 1, 0, 1], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]],
  [[[1, 1, 0, 1], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 0, 0]], [[1, 2, 1, 0], [1, 0, 0, 0], [1, 1, 0, 0], [1, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0]]],
  [[[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[1, 1, 1, 1], [2, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 0]], [[0, 1, 1, 1], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]],
  [[[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 1, 1, 1], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 0]], [[1, 1, 2, 2], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 0]], [[1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]],
  [[[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[1, 1, 0, 0], [2, 0, 0, 0], [1, 0, 0, 1], [1, 0, 0, 0]], [[0, 1, 0, 0], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 0, 0]]],
  [[[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 1, 0, 0], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 0, 0]], [[1, 1, 1, 1], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 0, 0]]]] : List (List (List (List Nat)))).getD x []).getD y []).getD r []).getD s 0
/-- the coefficients of the pairs in one block -/
def cq (x y r : Nat) : Nat := ((([[[4, 2, 1, 1], [3, 2, 0, 1], [0, 0, 0, 0], [1, 0, 0, 0], [1, 0, 0, 0], [1, 0, 0, 0]],
  [[3, 2, 0, 1], [4, 2, 1, 1], [0, 0, 0, 0], [1, 0, 0, 0], [1, 0, 1, 0], [2, 0, 1, 0]],
  [[0, 0, 0, 0], [0, 0, 0, 0], [4, 2, 1, 1], [3, 2, 1, 1], [3, 0, 0, 0], [2, 0, 0, 0]],
  [[1, 0, 0, 0], [1, 0, 0, 0], [3, 2, 1, 1], [4, 2, 1, 1], [4, 0, 0, 0], [3, 0, 0, 0]],
  [[1, 0, 0, 0], [1, 0, 1, 0], [3, 0, 0, 0], [4, 0, 0, 0], [4, 2, 1, 1], [3, 2, 1, 1]],
  [[1, 0, 0, 0], [2, 0, 1, 0], [2, 0, 0, 0], [3, 0, 0, 0], [3, 2, 1, 1], [4, 2, 1, 1]]] : List (List (List Nat))).getD x []).getD y []).getD r 0
theorem cf_co : ∀ x, x < 6 → ∀ y, y < 6 → ∀ r, r < 4 → (∀ s, s < 4 → (if x ≤ y then cf (G x) (G y) (fun I => (tab x I).val) (fun I => (tab y I).val) r s
    else cf (G y) (G x) (fun I => (tab y I).val) (fun I => (tab x I).val) r s) = co x y r s) ∧
    (if x ≤ y then ct (fun I => (tab x I).val) (fun I => (tab y I).val) r else ct (fun I => (tab y I).val) (fun I => (tab x I).val) r) = cq x y r := by decide +kernel
/-- crossings of two vertices of the types `x` and `y` -/
def M (z e x y : Nat) : Nat := (sumN 4 fun r => (sumN 4 fun s => co x y r s * va z e s) * va z e r) + sumN 4 fun r => cq x y r * tri (va z e r)
theorem cost_M (z e : Nat) (L : List (Nat × Nat)) {x y : Nat} (hx : x < 6) (hy : y < 6) : (plan z e L).cost x y = M z e x y := by
  have h := cf_co x hx y hy
  rw [cost_eq]
  unfold M
  rw [sumN_congr (n := 4) (G := fun r => (sumN 4 fun s => (if x ≤ y then cf (G x) (G y) (fun I => (tab x I).val) (fun I => (tab y I).val) r s
    else cf (G y) (G x) (fun I => (tab y I).val) (fun I => (tab x I).val) r s) * va z e s) * va z e r) fun r hr => by rw [sumN_congr fun s hs => by rw [← (h r hr).1 s hs]]]
  rw [sumN_congr (n := 4) (F := fun r => cq x y r * tri (va z e r)) (G := fun r => (if x ≤ y then ct (fun I => (tab x I).val) (fun I => (tab y I).val) r else ct (fun I => (tab y I).val) (fun I => (tab x I).val) r) * tri (va z e r))
    fun r hr => by rw [← (h r hr).2]]
  split
  · rw [bcost_poly]
  · rw [bcost_poly]
end BookCrossing.Ratio
