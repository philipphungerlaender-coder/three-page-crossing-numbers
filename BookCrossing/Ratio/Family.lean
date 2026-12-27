import BookCrossing.Ratio.Count
/-!
# Drawings of `K_{m,n}` for `m = 3 a + 1` with classes of any sizes

The classes of the second part have `Y0`, `Y1` and `Y2` vertices. The first part is divided into the same eight blocks as in `Ratio/Upper.lean`, with `z = 1`. The second part has vertices of eight types with the
multiplicities `Y0 - N, N, Y1 - l, l - p, p, q, k - q, Y2 - k`, where `p` and `q` are 0 or 1. The first, third, fourth, seventh and eighth type are the types from `One/Upper.lean`. The second type differs from the first one
in one edge. The fifth and the sixth type differ from the fourth and the seventh one in the edges to the seventh block, which has `a - 1` vertices.
-/
namespace BookCrossing.Ratio.Family
open BookCrossing BookCrossing.Check BookCrossing.Num BookCrossing.Blocks BookCrossing.Ratio

/-- the gap of a type: number of blocks before it -/
def G (x : Nat) : Nat := [2, 2, 6, 6, 6, 7, 7, 7].getD x 7
/-- page of the edges of a type to a block -/
def tab (x I : Nat) : Fin 3 := ([[1, 0, 2, 2, 2, 2, 0, 1], [1, 0, 2, 1, 2, 2, 0, 1], [2, 2, 0, 0, 0, 1, 1, 2], [2, 0, 0, 0, 0, 1, 1, 2], [2, 0, 0, 0, 0, 1, 0, 2],
  [0, 0, 0, 1, 1, 1, 0, 2], [0, 0, 0, 1, 1, 1, 2, 2], [0, 0, 1, 1, 1, 1, 2, 2]].getD x []).getD I 0
/-- the second part: the types with their multiplicities -/
def mult (x0 x1 x2 x3 x4 x5 x6 x7 : Nat) : List (Nat × Nat) := [(0, x0), (1, x1), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7)]
def plan (z e : Nat) (L : List (Nat × Nat)) : Plan (3 * (z + e) + 4) where
  c := 8
  gap x := off (k z e) (G x)
  pg x i := tab x (blk z e i)
  W := spread L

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

/-- the coefficients of the products of two block sizes -/
def co (x y r s : Nat) : Nat := (((([[[[1, 1, 1, 1], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 0, 0]], [[1, 1, 0, 1], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]],
  [[[1, 1, 0, 1], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 0, 0]], [[1, 1, 0, 1], [1, 0, 0, 0], [1, 1, 0, 0], [1, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0]]],
  [[[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[1, 1, 1, 1], [2, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 0]], [[0, 1, 1, 1], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 0]], [[0, 1, 1, 1], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]],
  [[[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 1, 1, 1], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 0]], [[1, 1, 2, 2], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 0]], [[1, 1, 2, 2], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 0]], [[1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]],
  [[[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 1, 1, 1], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 0]], [[1, 1, 2, 2], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 0]], [[1, 1, 2, 2], [2, 0, 1, 1], [0, 0, 0, 1], [0, 0, 0, 0]], [[1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]],
  [[[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[1, 2, 0, 0], [2, 1, 0, 0], [1, 0, 0, 1], [1, 0, 0, 0]], [[1, 1, 0, 0], [2, 0, 0, 0], [1, 0, 0, 1], [1, 0, 0, 0]], [[0, 1, 0, 0], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 0, 0]]],
  [[[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[1, 1, 0, 0], [2, 0, 0, 0], [1, 0, 0, 1], [1, 0, 0, 0]], [[1, 1, 0, 0], [2, 0, 0, 0], [1, 0, 0, 1], [1, 0, 0, 0]], [[0, 1, 0, 0], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 0, 0]]],
  [[[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 1, 0, 0], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 0, 0]], [[0, 1, 0, 0], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 0, 0]], [[1, 1, 1, 1], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 0, 0]]]] : List (List (List (List Nat)))).getD x []).getD y []).getD r []).getD s 0
/-- the coefficients of the pairs in one block -/
def cq (x y r : Nat) : Nat := ((([[[4, 2, 1, 1], [4, 2, 0, 1], [0, 0, 0, 0], [1, 0, 0, 0], [1, 1, 0, 0], [1, 1, 0, 0], [1, 0, 0, 0], [1, 0, 0, 0]],
  [[4, 2, 0, 1], [4, 2, 1, 1], [0, 0, 0, 0], [1, 0, 0, 0], [1, 1, 0, 0], [1, 1, 1, 0], [1, 0, 1, 0], [1, 0, 1, 0]],
  [[0, 0, 0, 0], [0, 0, 0, 0], [4, 2, 1, 1], [3, 2, 1, 1], [3, 1, 1, 1], [3, 0, 0, 0], [3, 0, 0, 0], [2, 0, 0, 0]],
  [[1, 0, 0, 0], [1, 0, 0, 0], [3, 2, 1, 1], [4, 2, 1, 1], [4, 1, 1, 1], [4, 0, 0, 0], [4, 0, 0, 0], [3, 0, 0, 0]],
  [[1, 1, 0, 0], [1, 1, 0, 0], [3, 1, 1, 1], [4, 1, 1, 1], [4, 2, 1, 1], [4, 1, 0, 0], [4, 0, 0, 0], [3, 0, 0, 0]],
  [[1, 1, 0, 0], [1, 1, 1, 0], [3, 0, 0, 0], [4, 0, 0, 0], [4, 1, 0, 0], [4, 2, 1, 1], [4, 1, 1, 1], [3, 1, 1, 1]],
  [[1, 0, 0, 0], [1, 0, 1, 0], [3, 0, 0, 0], [4, 0, 0, 0], [4, 0, 0, 0], [4, 1, 1, 1], [4, 2, 1, 1], [3, 2, 1, 1]],
  [[1, 0, 0, 0], [1, 0, 1, 0], [2, 0, 0, 0], [3, 0, 0, 0], [3, 0, 0, 0], [3, 1, 1, 1], [3, 2, 1, 1], [4, 2, 1, 1]]] : List (List (List Nat))).getD x []).getD y []).getD r 0
theorem cf_co : ∀ x, x < 8 → ∀ y, y < 8 → ∀ r, r < 4 → (∀ s, s < 4 → (if x ≤ y then cf (G x) (G y) (fun I => (tab x I).val) (fun I => (tab y I).val) r s
    else cf (G y) (G x) (fun I => (tab y I).val) (fun I => (tab x I).val) r s) = co x y r s) ∧
    (if x ≤ y then ct (fun I => (tab x I).val) (fun I => (tab y I).val) r else ct (fun I => (tab y I).val) (fun I => (tab x I).val) r) = cq x y r := by decide +kernel
/-- crossings of two vertices of the types `x` and `y` -/
def M (z e x y : Nat) : Nat := (sumN 4 fun r => (sumN 4 fun s => co x y r s * va z e s) * va z e r) + sumN 4 fun r => cq x y r * tri (va z e r)
theorem cost_M (z e : Nat) (L : List (Nat × Nat)) {x y : Nat} (hx : x < 8) (hy : y < 8) : (plan z e L).cost x y = M z e x y := by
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
/-- the costs for `z = 1`; here `1 + e = a - 1` -/
theorem M_val (e : Nat) : (M 1 e 0 0 = cD 1 e ∧ M 1 e 0 1 + (1) = cD 1 e ∧ M 1 e 0 2 = 0 ∧ M 1 e 0 3 = 1 + e ∧ M 1 e 0 4 = 1 + e + tri (1 + e) ∧ M 1 e 0 5 = 1 + e + tri (1 + e) ∧ M 1 e 0 6 = 1 + e ∧ M 1 e 0 7 = 0) ∧
    (M 1 e 1 1 = cD 1 e ∧ M 1 e 1 2 = 0 ∧ M 1 e 1 3 = 1 + e ∧ M 1 e 1 4 = 1 + e + tri (1 + e) ∧ M 1 e 1 5 = 1 + e + tri (1 + e) ∧ M 1 e 1 6 = 1 + e ∧ M 1 e 1 7 = 1) ∧
    (M 1 e 2 2 = cD 1 e ∧ M 1 e 2 3 + (1 + e + 1) = cD 1 e ∧ M 1 e 2 4 + (1 + e + tri (1 + e) + 1) = cD 1 e ∧ M 1 e 2 5 = 0 ∧ M 1 e 2 6 = 0 ∧ M 1 e 2 7 = 0) ∧
    (M 1 e 3 3 = cD 1 e ∧ M 1 e 3 4 + (tri (1 + e)) = cD 1 e ∧ M 1 e 3 5 = 1 ∧ M 1 e 3 6 = 1 ∧ M 1 e 3 7 = 0) ∧
    (M 1 e 4 4 = cD 1 e + (2 * (1 + e) + 2 * tri (1 + e)) ∧ M 1 e 4 5 = tri (1 + e) + 1 ∧ M 1 e 4 6 = 1 ∧ M 1 e 4 7 = 0) ∧
    (M 1 e 5 5 = cD 1 e + (2 * (1 + e) + 2 * tri (1 + e)) ∧ M 1 e 5 6 + (tri (1 + e)) = cD 1 e ∧ M 1 e 5 7 + (1 + e + tri (1 + e) + 1) = cD 1 e) ∧
    (M 1 e 6 6 = cD 1 e ∧ M 1 e 6 7 + (1 + e + 1) = cD 1 e) ∧
    (M 1 e 7 7 = cD 1 e) := by
  have h2 := tri_two e
  simp only [M, sumN, co, cq, va, cD, List.getD_cons_zero, List.getD_cons_succ, tri_one, tri_add, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero, Nat.mul_one, Nat.mul_zero]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> grind

/-! ### The number of crossings -/
theorem plan_length (z e x0 x1 x2 x3 x4 x5 x6 x7 : Nat) : (plan z e (mult x0 x1 x2 x3 x4 x5 x6 x7)).W.length = x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 := by
  show (spread _).length = _
  rw [spread_length]
  simp only [mult, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
theorem plan_ok (z e x0 x1 x2 x3 x4 x5 x6 x7 : Nat) (h : 0 < x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) : (plan z e (mult x0 x1 x2 x3 x4 x5 x6 x7)).Ok where
  pos := by rw [plan_length]; exact h
  lt x hx := by
    have h := mem_spread hx
    simp only [mult, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    show x < 8
    omega
  mono y hy x hxy := by
    have key : ∀ y, y < 8 → ∀ x, x < y → G x ≤ G y := by decide
    exact off_le (k z e) (key y hy x hxy)
/-- the number of crossings if every type `x` occurs `x_i` times -/
theorem crossings_mult (e x0 x1 x2 x3 x4 x5 x6 x7 : Nat) (h0 : 0 < x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) :
    2 * (crossings ((plan 1 e (mult x0 x1 x2 x3 x4 x5 x6 x7)).drawing (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7)) : Int) =
    (cD 1 e) * (x0 * x0 - x0) + (cD 1 e) * (x1 * x1 - x1) + (cD 1 e) * (x2 * x2 - x2) + (cD 1 e) * (x3 * x3 - x3) + (cD 1 e + (2 * (1 + e) + 2 * tri (1 + e))) * (x4 * x4 - x4) + (cD 1 e + (2 * (1 + e) + 2 * tri (1 + e))) * (x5 * x5 - x5) + (cD 1 e) * (x6 * x6 - x6) + (cD 1 e) * (x7 * x7 - x7)
      + 2 * ((cD 1 e - (1)) * (x0 * x1) + (1 + e) * (x0 * x3) + (1 + e + tri (1 + e)) * (x0 * x4) + (1 + e + tri (1 + e)) * (x0 * x5) + (1 + e) * (x0 * x6) + (1 + e) * (x1 * x3) + (1 + e + tri (1 + e)) * (x1 * x4) + (1 + e + tri (1 + e)) * (x1 * x5) + (1 + e) * (x1 * x6) + (1) * (x1 * x7) + (cD 1 e - (1 + e + 1)) * (x2 * x3) + (cD 1 e - (1 + e + tri (1 + e) + 1)) * (x2 * x4) + (cD 1 e - (tri (1 + e))) * (x3 * x4) + (1) * (x3 * x5) + (1) * (x3 * x6) + (tri (1 + e) + 1) * (x4 * x5) + (1) * (x4 * x6) + (cD 1 e - (tri (1 + e))) * (x5 * x6) + (cD 1 e - (1 + e + tri (1 + e) + 1)) * (x5 * x7) + (cD 1 e - (1 + e + 1)) * (x6 * x7)) := by
  have h1 := Plan.crossings_eq (P := plan 1 e (mult x0 x1 x2 x3 x4 x5 x6 x7)) (Nat.succ_pos _) (plan_ok 1 e x0 x1 x2 x3 x4 x5 x6 x7 h0)
  have h2 := dsum_eq_pairs (plan 1 e (mult x0 x1 x2 x3 x4 x5 x6 x7)).Co (fun x y => by unfold Plan.Co; rw [Plan.cost_symm]) (plan 1 e (mult x0 x1 x2 x3 x4 x5 x6 x7)).W
  rw [← h1, plan_length] at h2
  have e1 : ∀ x y : Nat, x < 8 → y < 8 → (plan 1 e (mult x0 x1 x2 x3 x4 x5 x6 x7)).Co x y = (M 1 e x y : Int) := fun x y hx hy => congrArg Int.ofNat (cost_M 1 e _ hx hy)
  have e2 : ∀ x y : Nat, (plan 1 e (mult x0 x1 x2 x3 x4 x5 x6 x7)).Co x y = (plan 1 e (mult x0 x1 x2 x3 x4 x5 x6 x7)).Co y x := fun x y => by unfold Plan.Co; rw [Plan.cost_symm]
  have h3 : dsum (plan 1 e (mult x0 x1 x2 x3 x4 x5 x6 x7)).Co (plan 1 e (mult x0 x1 x2 x3 x4 x5 x6 x7)).W = dsum (plan 1 e (mult x0 x1 x2 x3 x4 x5 x6 x7)).Co (spread (mult x0 x1 x2 x3 x4 x5 x6 x7)) := rfl
  have h4 : lsum (fun a => (plan 1 e (mult x0 x1 x2 x3 x4 x5 x6 x7)).Co a a) (plan 1 e (mult x0 x1 x2 x3 x4 x5 x6 x7)).W = lsum (fun a => (plan 1 e (mult x0 x1 x2 x3 x4 x5 x6 x7)).Co a a) (spread (mult x0 x1 x2 x3 x4 x5 x6 x7)) := rfl
  rw [h3, h4, dsum_spread, lsum_spread] at h2
  generalize crossings ((plan 1 e (mult x0 x1 x2 x3 x4 x5 x6 x7)).drawing (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7)) = X at *
  generalize (plan 1 e (mult x0 x1 x2 x3 x4 x5 x6 x7)).Co = F at *
  clear h1 h3 h4 h0
  simp only [mult, lsum] at h2
  rw [e2 1 0, e2 2 0, e2 2 1, e2 3 0, e2 3 1, e2 3 2, e2 4 0, e2 4 1, e2 4 2, e2 4 3, e2 5 0, e2 5 1, e2 5 2, e2 5 3, e2 5 4, e2 6 0, e2 6 1, e2 6 2, e2 6 3, e2 6 4, e2 6 5, e2 7 0, e2 7 1, e2 7 2, e2 7 3, e2 7 4, e2 7 5, e2 7 6,
    e1 0 0 (by decide) (by decide), e1 0 1 (by decide) (by decide), e1 0 2 (by decide) (by decide), e1 0 3 (by decide) (by decide), e1 0 4 (by decide) (by decide), e1 0 5 (by decide) (by decide), e1 0 6 (by decide) (by decide), e1 0 7 (by decide) (by decide), e1 1 1 (by decide) (by decide), e1 1 2 (by decide) (by decide), e1 1 3 (by decide) (by decide), e1 1 4 (by decide) (by decide), e1 1 5 (by decide) (by decide), e1 1 6 (by decide) (by decide), e1 1 7 (by decide) (by decide), e1 2 2 (by decide) (by decide), e1 2 3 (by decide) (by decide), e1 2 4 (by decide) (by decide), e1 2 5 (by decide) (by decide), e1 2 6 (by decide) (by decide), e1 2 7 (by decide) (by decide), e1 3 3 (by decide) (by decide), e1 3 4 (by decide) (by decide), e1 3 5 (by decide) (by decide), e1 3 6 (by decide) (by decide), e1 3 7 (by decide) (by decide), e1 4 4 (by decide) (by decide), e1 4 5 (by decide) (by decide), e1 4 6 (by decide) (by decide), e1 4 7 (by decide) (by decide), e1 5 5 (by decide) (by decide), e1 5 6 (by decide) (by decide), e1 5 7 (by decide) (by decide), e1 6 6 (by decide) (by decide), e1 6 7 (by decide) (by decide), e1 7 7 (by decide) (by decide)] at h2
  obtain ⟨⟨m00, m01, m02, m03, m04, m05, m06, m07⟩, ⟨m11, m12, m13, m14, m15, m16, m17⟩, ⟨m22, m23, m24, m25, m26, m27⟩, ⟨m33, m34, m35, m36, m37⟩, ⟨m44, m45, m46, m47⟩, ⟨m55, m56, m57⟩, ⟨m66, m67⟩, m77⟩ := M_val e
  rw [m00, m02, m03, m04, m05, m06, m07, m11, m12, m13, m14, m15, m16, m17, m22, m25, m26, m27, m33, m35, m36, m37, m44, m45, m46, m47, m55, m66, m77] at h2
  have n01 : (M 1 e 0 1 : Int) = cD 1 e - (1) := by omega
  have n23 : (M 1 e 2 3 : Int) = cD 1 e - (1 + e + 1) := by omega
  have n24 : (M 1 e 2 4 : Int) = cD 1 e - (1 + e + tri (1 + e) + 1) := by omega
  have n34 : (M 1 e 3 4 : Int) = cD 1 e - (tri (1 + e)) := by omega
  have n56 : (M 1 e 5 6 : Int) = cD 1 e - (tri (1 + e)) := by omega
  have n57 : (M 1 e 5 7 : Int) = cD 1 e - (1 + e + tri (1 + e) + 1) := by omega
  have n67 : (M 1 e 6 7 : Int) = cD 1 e - (1 + e + 1) := by omega
  rw [n01, n23, n24, n34, n56, n57, n67] at h2
  clear m00 m01 m02 m03 m04 m05 m06 m07 m11 m12 m13 m14 m15 m16 m17 m22 m23 m24 m25 m26 m27 m33 m34 m35 m36 m37 m44 m45 m46 m47 m55 m56 m57 m66 m67 m77 n01 n23 n24 n34 n56 n57 n67 e1 e2
  push_cast at h2 ⊢
  generalize (cD 1 e : Int) = c at *
  generalize (tri (1 + e) : Int) = t at *
  grind

theorem tri_int (n : Nat) : 2 * (tri n : Int) = n * n - n := by
  have h : 2 * (tri n : Int) + n = n * n := by exact_mod_cast tri_two n
  omega
/-- **The drawings** for `m = 3 a + 1` with classes of the sizes `Y0`, `Y1`, `Y2`; here `tri x = x (x - 1) / 2` -/
theorem exists_drawing {n : Nat} (a Y0 Y1 Y2 k l N p q : Nat) (hn : n = Y0 + Y1 + Y2) (h0 : 1 ≤ n) (ha : 2 ≤ a) (hN : N ≤ Y0) (hk : k ≤ Y2) (hl : l ≤ Y1) (hp : p ≤ 1) (hq : q ≤ 1) (hpl : p ≤ l) (hqk : q ≤ k) :
    ∃ D : BookDrawing (3 * a + 1) n 3, (crossings D : Int) = (3 * tri a + a) * (tri Y0 + tri Y1 + tri Y2) - a * (l * (Y1 - l) + k * (Y2 - k)) + (a - 1) * (Y0 * (k + l)) + k * l
      - N * (Y0 - N - Y2 + k) + tri (a - 1) * (p * (Y0 - Y1 + 1) + q * (Y0 - Y2 + 1) + p * q) := by
  obtain ⟨e, rfl⟩ : ∃ e, a = e + 2 := ⟨a - 2, by omega⟩
  obtain ⟨x0, rfl⟩ : ∃ x0, Y0 = x0 + N := ⟨Y0 - N, by omega⟩
  obtain ⟨x2, rfl⟩ : ∃ x2, Y1 = x2 + l := ⟨Y1 - l, by omega⟩
  obtain ⟨x3, rfl⟩ : ∃ x3, l = x3 + p := ⟨l - p, by omega⟩
  obtain ⟨x7, rfl⟩ : ∃ x7, Y2 = x7 + k := ⟨Y2 - k, by omega⟩
  obtain ⟨x6, rfl⟩ : ∃ x6, k = x6 + q := ⟨k - q, by omega⟩
  have hm : 3 * (1 + e) + 4 = 3 * (e + 2) + 1 := by omega
  obtain rfl : n = x0 + N + x2 + x3 + p + q + x6 + x7 := by omega
  have key := crossings_mult e x0 N x2 x3 p q x6 x7 h0
  rw [← hm]
  refine ⟨(plan 1 e (mult x0 N x2 x3 p q x6 x7)).drawing (x0 + N + x2 + x3 + p + q + x6 + x7), ?_⟩
  generalize crossings ((plan 1 e (mult x0 N x2 x3 p q x6 x7)).drawing (x0 + N + x2 + x3 + p + q + x6 + x7)) = X at *
  have t1 : 2 * (tri (1 + e) : Int) = (1 + e) * (1 + e) - (1 + e) := tri_int (1 + e)
  have t2 : 2 * (tri (e + 2) : Int) = (e + 2) * (e + 2) - (e + 2) := tri_int (e + 2)
  have t3 := tri_int (x0 + N)
  have t4 := tri_int (x2 + (x3 + p))
  have t5 := tri_int (x7 + (x6 + q))
  have hc : 2 * (cD 1 e : Int) = 3 * ((e + 2) * (e + 2)) - (e + 2) := by
    have : (cD 1 e : Int) = 3 * tri (1 + e) + 4 * (1 + e) + 1 := by unfold cD; push_cast; rfl
    rw [this]; grind
  have ed : e + 2 - 1 = 1 + e := by omega
  have hp2 : (p : Int) * p = p := by rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> rfl
  have hq2 : (q : Int) * q = q := by rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> rfl
  rw [ed]
  clear hm h0 hN hk hl ha ed hp hq hpl hqk
  push_cast at key t3 t4 t5 ⊢
  generalize (tri (1 + e) : Int) = t at *
  generalize (tri (e + 2) : Int) = s at *
  generalize (tri (x0 + N) : Int) = r0 at *
  generalize (tri (x2 + (x3 + p)) : Int) = r1 at *
  generalize (tri (x7 + (x6 + q)) : Int) = r2 at *
  generalize (cD 1 e : Int) = c at *
  have hs : 3 * s + ((e : Int) + 1 + 1) = c := by omega
  have g : ∀ u v : Int, 2 * u = 2 * v → u = v := by intros; omega
  apply g
  have w : 2 * (c * (r0 + r1 + r2)) = c * (2 * r0 + 2 * r1 + 2 * r2) := by grind
  rw [t3, t4, t5] at w
  rw [key, hs]
  generalize c * (r0 + r1 + r2) = W at *
  clear key hs g t1 t2 t3 t4 t5 hc
  grind
end BookCrossing.Ratio.Family
