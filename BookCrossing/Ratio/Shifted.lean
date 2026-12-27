import BookCrossing.Ratio.Count
/-!
# Drawings of `K_{m,n}` for `m = 3 a + 1` with a small class of the second part

The classes of the second part have `A - 1`, `A + p` and `A + q` vertices, where `A = ⌊n / 3⌋`. The first part is divided into the same eight blocks as in `Ratio/Upper.lean`, with `z = 1`. The second part has
vertices of seven types with the multiplicities `A - 1 - N, N, A + p - l, l - 1, 1, k, A + q - k`. The first, third, fourth, sixth and seventh type are the types from `One/Upper.lean`. The second type differs from the
first one in one edge, and the fifth type from the fourth one in the edges to the seventh block, which has `a - 1` vertices.
-/
namespace BookCrossing.Ratio.Shifted
open BookCrossing BookCrossing.Check BookCrossing.Num BookCrossing.Blocks BookCrossing.Ratio

/-- the gap of a type: number of blocks before it -/
def G (x : Nat) : Nat := [2, 2, 6, 6, 6, 7, 7].getD x 7
/-- page of the edges of a type to a block -/
def tab (x I : Nat) : Fin 3 := ([[1, 0, 2, 2, 2, 2, 0, 1], [1, 0, 2, 1, 2, 2, 0, 1], [2, 2, 0, 0, 0, 1, 1, 2], [2, 0, 0, 0, 0, 1, 1, 2], [2, 0, 0, 0, 0, 1, 0, 2],
  [0, 0, 0, 1, 1, 1, 2, 2], [0, 0, 1, 1, 1, 1, 2, 2]].getD x []).getD I 0
/-- the second part: the types with their multiplicities -/
def mult (x0 x1 x2 x3 x5 x6 : Nat) : List (Nat × Nat) := [(0, x0), (1, x1), (2, x2), (3, x3), (4, 1), (5, x5), (6, x6)]
def plan (z e : Nat) (L : List (Nat × Nat)) : Plan (3 * (z + e) + 4) where
  c := 7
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
def co (x y r s : Nat) : Nat := (((([[[[1, 1, 1, 1], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 0, 0]], [[1, 1, 0, 1], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]],
  [[[1, 1, 0, 1], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 0, 0]], [[1, 1, 0, 1], [1, 0, 0, 0], [1, 1, 0, 0], [1, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0]]],
  [[[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[1, 1, 1, 1], [2, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 0]], [[0, 1, 1, 1], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 0]], [[0, 1, 1, 1], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]],
  [[[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 1, 1, 1], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 0]], [[1, 1, 2, 2], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 0]], [[1, 1, 2, 2], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 0]], [[1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]],
  [[[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 1, 1, 1], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 0]], [[1, 1, 2, 2], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 0]], [[1, 1, 2, 2], [2, 0, 1, 1], [0, 0, 0, 1], [0, 0, 0, 0]], [[1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]],
  [[[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[1, 1, 0, 0], [2, 0, 0, 0], [1, 0, 0, 1], [1, 0, 0, 0]], [[0, 1, 0, 0], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 0, 0]]],
  [[[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 1, 0, 0], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 0, 0]], [[1, 1, 1, 1], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 0, 0]]]] : List (List (List (List Nat)))).getD x []).getD y []).getD r []).getD s 0
/-- the coefficients of the pairs in one block -/
def cq (x y r : Nat) : Nat := ((([[[4, 2, 1, 1], [4, 2, 0, 1], [0, 0, 0, 0], [1, 0, 0, 0], [1, 1, 0, 0], [1, 0, 0, 0], [1, 0, 0, 0]],
  [[4, 2, 0, 1], [4, 2, 1, 1], [0, 0, 0, 0], [1, 0, 0, 0], [1, 1, 0, 0], [1, 0, 1, 0], [1, 0, 1, 0]],
  [[0, 0, 0, 0], [0, 0, 0, 0], [4, 2, 1, 1], [3, 2, 1, 1], [3, 1, 1, 1], [3, 0, 0, 0], [2, 0, 0, 0]],
  [[1, 0, 0, 0], [1, 0, 0, 0], [3, 2, 1, 1], [4, 2, 1, 1], [4, 1, 1, 1], [4, 0, 0, 0], [3, 0, 0, 0]],
  [[1, 1, 0, 0], [1, 1, 0, 0], [3, 1, 1, 1], [4, 1, 1, 1], [4, 2, 1, 1], [4, 0, 0, 0], [3, 0, 0, 0]],
  [[1, 0, 0, 0], [1, 0, 1, 0], [3, 0, 0, 0], [4, 0, 0, 0], [4, 0, 0, 0], [4, 2, 1, 1], [3, 2, 1, 1]],
  [[1, 0, 0, 0], [1, 0, 1, 0], [2, 0, 0, 0], [3, 0, 0, 0], [3, 0, 0, 0], [3, 2, 1, 1], [4, 2, 1, 1]]] : List (List (List Nat))).getD x []).getD y []).getD r 0
theorem cf_co : ∀ x, x < 7 → ∀ y, y < 7 → ∀ r, r < 4 → (∀ s, s < 4 → (if x ≤ y then cf (G x) (G y) (fun I => (tab x I).val) (fun I => (tab y I).val) r s
    else cf (G y) (G x) (fun I => (tab y I).val) (fun I => (tab x I).val) r s) = co x y r s) ∧
    (if x ≤ y then ct (fun I => (tab x I).val) (fun I => (tab y I).val) r else ct (fun I => (tab y I).val) (fun I => (tab x I).val) r) = cq x y r := by decide +kernel
/-- crossings of two vertices of the types `x` and `y` -/
def M (z e x y : Nat) : Nat := (sumN 4 fun r => (sumN 4 fun s => co x y r s * va z e s) * va z e r) + sumN 4 fun r => cq x y r * tri (va z e r)
theorem cost_M (z e : Nat) (L : List (Nat × Nat)) {x y : Nat} (hx : x < 7) (hy : y < 7) : (plan z e L).cost x y = M z e x y := by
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
/-- the costs for `z = 1`, with `d = e + 1` -/
theorem M_val (e : Nat) : (M 1 e 0 0 = cD 1 e ∧ M 1 e 0 1 + 1 = cD 1 e ∧ M 1 e 0 2 = 0 ∧ M 1 e 0 3 = 1 + e ∧ M 1 e 0 4 = 1 + e + tri (1 + e) ∧ M 1 e 0 5 = 1 + e ∧ M 1 e 0 6 = 0) ∧
    (M 1 e 1 1 = cD 1 e ∧ M 1 e 1 2 = 0 ∧ M 1 e 1 3 = 1 + e ∧ M 1 e 1 4 = 1 + e + tri (1 + e) ∧ M 1 e 1 5 = 1 + e ∧ M 1 e 1 6 = 1) ∧
    (M 1 e 2 2 = cD 1 e ∧ M 1 e 2 3 + (1 + e + 1) = cD 1 e ∧ M 1 e 2 4 + (1 + e + 1 + tri (1 + e)) = cD 1 e ∧ M 1 e 2 5 = 0 ∧ M 1 e 2 6 = 0) ∧
    (M 1 e 3 3 = cD 1 e ∧ M 1 e 3 4 + tri (1 + e) = cD 1 e ∧ M 1 e 3 5 = 1 ∧ M 1 e 3 6 = 0) ∧ (M 1 e 4 5 = 1 ∧ M 1 e 4 6 = 0) ∧
    (M 1 e 5 5 = cD 1 e ∧ M 1 e 5 6 + (1 + e + 1) = cD 1 e ∧ M 1 e 6 6 = cD 1 e) := by
  have h2 := tri_two e
  simp only [M, sumN, co, cq, va, cD, List.getD_cons_zero, List.getD_cons_succ, tri_one, tri_add, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero, Nat.mul_one, Nat.mul_zero]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> grind

/-! ### The number of crossings -/
theorem plan_length (z e x0 x1 x2 x3 x5 x6 : Nat) : (plan z e (mult x0 x1 x2 x3 x5 x6)).W.length = x0 + x1 + x2 + x3 + 1 + x5 + x6 := by
  show (spread _).length = _
  rw [spread_length]
  simp only [mult, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
theorem plan_ok (z e x0 x1 x2 x3 x5 x6 : Nat) : (plan z e (mult x0 x1 x2 x3 x5 x6)).Ok where
  pos := by rw [plan_length]; omega
  lt x hx := by
    have h := mem_spread hx
    simp only [mult, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    show x < 7
    omega
  mono y hy x hxy := by
    have key : ∀ y, y < 7 → ∀ x, x < y → G x ≤ G y := by decide
    exact off_le (k z e) (key y hy x hxy)
/-- the number of crossings if every type `x` occurs `x_i` times -/
theorem crossings_mult (e x0 x1 x2 x3 x5 x6 : Nat) : 2 * (crossings ((plan 1 e (mult x0 x1 x2 x3 x5 x6)).drawing (x0 + x1 + x2 + x3 + 1 + x5 + x6)) : Int) =
    cD 1 e * (x0 * x0 - x0 + (x1 * x1 - x1) + (x2 * x2 - x2) + (x3 * x3 - x3) + (x5 * x5 - x5) + (x6 * x6 - x6))
      + 2 * ((cD 1 e - 1) * (x0 * x1) + (1 + e) * ((x0 + x1) * x3) + (1 + e + tri (1 + e)) * (x0 + x1) + (1 + e) * ((x0 + x1) * x5) + x1 * x6
      + (cD 1 e - (1 + e + 1)) * (x2 * x3 + x5 * x6) + (cD 1 e - (1 + e + 1 + tri (1 + e))) * x2 + (cD 1 e - tri (1 + e)) * x3 + x3 * x5 + x5) := by
  have h1 := Plan.crossings_eq (P := plan 1 e (mult x0 x1 x2 x3 x5 x6)) (Nat.succ_pos _) (plan_ok 1 e x0 x1 x2 x3 x5 x6)
  have h2 := dsum_eq_pairs (plan 1 e (mult x0 x1 x2 x3 x5 x6)).Co (fun x y => by unfold Plan.Co; rw [Plan.cost_symm]) (plan 1 e (mult x0 x1 x2 x3 x5 x6)).W
  rw [← h1, plan_length] at h2
  have e1 : ∀ x y : Nat, x < 7 → y < 7 → (plan 1 e (mult x0 x1 x2 x3 x5 x6)).Co x y = (M 1 e x y : Int) := fun x y hx hy => congrArg Int.ofNat (cost_M 1 e _ hx hy)
  have e2 : ∀ x y : Nat, (plan 1 e (mult x0 x1 x2 x3 x5 x6)).Co x y = (plan 1 e (mult x0 x1 x2 x3 x5 x6)).Co y x := fun x y => by unfold Plan.Co; rw [Plan.cost_symm]
  have h3 : dsum (plan 1 e (mult x0 x1 x2 x3 x5 x6)).Co (plan 1 e (mult x0 x1 x2 x3 x5 x6)).W = dsum (plan 1 e (mult x0 x1 x2 x3 x5 x6)).Co (spread (mult x0 x1 x2 x3 x5 x6)) := rfl
  have h4 : lsum (fun a => (plan 1 e (mult x0 x1 x2 x3 x5 x6)).Co a a) (plan 1 e (mult x0 x1 x2 x3 x5 x6)).W = lsum (fun a => (plan 1 e (mult x0 x1 x2 x3 x5 x6)).Co a a) (spread (mult x0 x1 x2 x3 x5 x6)) := rfl
  rw [h3, h4, dsum_spread, lsum_spread] at h2
  generalize crossings ((plan 1 e (mult x0 x1 x2 x3 x5 x6)).drawing (x0 + x1 + x2 + x3 + 1 + x5 + x6)) = X at *
  generalize (plan 1 e (mult x0 x1 x2 x3 x5 x6)).Co = F at *
  clear h1 h3 h4
  simp only [mult, lsum] at h2
  rw [e2 1 0, e2 2 0, e2 2 1, e2 3 0, e2 3 1, e2 3 2, e2 4 0, e2 4 1, e2 4 2, e2 4 3, e2 5 0, e2 5 1, e2 5 2, e2 5 3, e2 5 4, e2 6 0, e2 6 1, e2 6 2, e2 6 3, e2 6 4, e2 6 5,
    e1 0 0 (by decide) (by decide), e1 0 1 (by decide) (by decide), e1 0 2 (by decide) (by decide), e1 0 3 (by decide) (by decide), e1 0 4 (by decide) (by decide), e1 0 5 (by decide) (by decide), e1 0 6 (by decide) (by decide), e1 1 1 (by decide) (by decide), e1 1 2 (by decide) (by decide), e1 1 3 (by decide) (by decide), e1 1 4 (by decide) (by decide), e1 1 5 (by decide) (by decide), e1 1 6 (by decide) (by decide), e1 2 2 (by decide) (by decide), e1 2 3 (by decide) (by decide), e1 2 4 (by decide) (by decide), e1 2 5 (by decide) (by decide), e1 2 6 (by decide) (by decide), e1 3 3 (by decide) (by decide), e1 3 4 (by decide) (by decide), e1 3 5 (by decide) (by decide), e1 3 6 (by decide) (by decide), e1 4 4 (by decide) (by decide), e1 4 5 (by decide) (by decide), e1 4 6 (by decide) (by decide), e1 5 5 (by decide) (by decide), e1 5 6 (by decide) (by decide), e1 6 6 (by decide) (by decide)] at h2
  obtain ⟨⟨m00, m01, m02, m03, m04, m05, m06⟩, ⟨m11, m12, m13, m14, m15, m16⟩, ⟨m22, m23, m24, m25, m26⟩, ⟨m33, m34, m35, m36⟩, ⟨m45, m46⟩, m55, m56, m66⟩ := M_val e
  rw [m00, m02, m03, m04, m05, m06, m11, m12, m13, m14, m15, m16, m22, m25, m26, m33, m35, m36, m45, m46, m55, m66] at h2
  have m01' : (M 1 e 0 1 : Int) = cD 1 e - 1 := by omega
  have m23' : (M 1 e 2 3 : Int) = cD 1 e - (1 + e + 1) := by omega
  have m24' : (M 1 e 2 4 : Int) = cD 1 e - (1 + e + 1 + tri (1 + e)) := by omega
  have m34' : (M 1 e 3 4 : Int) = cD 1 e - tri (1 + e) := by omega
  have m56' : (M 1 e 5 6 : Int) = cD 1 e - (1 + e + 1) := by omega
  rw [m01', m23', m24', m34', m56'] at h2
  generalize (M 1 e 4 4 : Int) = y at *
  clear m00 m01 m02 m03 m04 m05 m06 m11 m12 m13 m14 m15 m16 m22 m23 m24 m25 m26 m33 m34 m35 m36 m45 m46 m55 m56 m66 m01' m23' m24' m34' m56' e1 e2
  push_cast at h2 ⊢
  generalize (cD 1 e : Int) = c at *
  generalize (tri (1 + e) : Int) = t at *
  grind

theorem tri_int (n : Nat) : 2 * (tri n : Int) = n * n - n := by
  have h : 2 * (tri n : Int) + n = n * n := by exact_mod_cast tri_two n
  omega
/-- the drawing for `m = 3 a + 1` with classes of the sizes `A - 1`, `A + p`, `A + q`; here `tri x = x (x - 1) / 2` -/
theorem exists_drawing {n : Nat} (a A p q k l N : Nat) (hn : n + 1 = 3 * A + p + q) (ha : 2 ≤ a) (hN : N + 1 ≤ A) (hk : k ≤ A + q) (hl : 1 ≤ l) (hlA : l ≤ A + p) :
    ∃ D : BookDrawing (3 * a + 1) n 3, (crossings D : Int) =
      (3 * tri a + a) * (3 * tri A + (p + q - 1) * A) - (A * (k + l) - a * (k * k + l * l) - k * l + a * (p * l + q * k) + (a - 1) * (k + l) + (k * N - N * N - (q + 1) * N)
        - (3 * tri a + a) * (1 + tri p + tri q) + p * tri (a - 1)) := by
  obtain ⟨e, rfl⟩ : ∃ e, a = e + 2 := ⟨a - 2, by omega⟩
  obtain ⟨x0, rfl⟩ : ∃ x0, A = x0 + N + 1 := ⟨A - (N + 1), by omega⟩
  obtain ⟨x3, rfl⟩ : ∃ x3, l = x3 + 1 := ⟨l - 1, by omega⟩
  obtain ⟨x2, h2⟩ : ∃ x2, x2 + x3 = x0 + N + p := ⟨x0 + N + p - x3, by omega⟩
  obtain ⟨x6, h6⟩ : ∃ x6, x6 + k = x0 + N + 1 + q := ⟨x0 + N + 1 + q - k, by omega⟩
  have hm : 3 * (1 + e) + 4 = 3 * (e + 2) + 1 := by omega
  obtain rfl : n = x0 + N + x2 + x3 + 1 + k + x6 := by omega
  have key := crossings_mult e x0 N x2 x3 k x6
  rw [← hm]
  refine ⟨(plan 1 e (mult x0 N x2 x3 k x6)).drawing (x0 + N + x2 + x3 + 1 + k + x6), ?_⟩
  generalize crossings ((plan 1 e (mult x0 N x2 x3 k x6)).drawing (x0 + N + x2 + x3 + 1 + k + x6)) = X at *
  have x2' : (x2 : Int) = x0 + N + p - x3 := by omega
  have x6' : (x6 : Int) = x0 + N + 1 + q - k := by omega
  have t1 : 2 * (tri (1 + e) : Int) = (1 + e) * (1 + e) - (1 + e) := tri_int (1 + e)
  have t2 : 2 * (tri (e + 2) : Int) = (e + 2) * (e + 2) - (e + 2) := tri_int (e + 2)
  have t3 : 2 * (tri (x0 + N + 1) : Int) = (x0 + N + 1) * (x0 + N + 1) - (x0 + N + 1) := tri_int (x0 + N + 1)
  have t4 := tri_int p
  have t5 := tri_int q
  have hc : 2 * (cD 1 e : Int) = 3 * ((e + 2) * (e + 2)) - (e + 2) := by
    have : (cD 1 e : Int) = 3 * tri (1 + e) + 4 * (1 + e) + 1 := by unfold cD; push_cast; rfl
    rw [this]; grind
  have ed : e + 2 - 1 = 1 + e := by omega
  rw [x2', x6'] at key
  rw [ed]
  clear hm hn h2 h6 x2' x6' hN hk hl hlA ha ed
  push_cast at key ⊢
  generalize (tri (1 + e) : Int) = t at *
  generalize (tri (e + 2) : Int) = s at *
  generalize (tri (x0 + N + 1) : Int) = r at *
  generalize (tri p : Int) = u at *
  generalize (tri q : Int) = v at *
  generalize (cD 1 e : Int) = c at *
  have hs : 3 * s + ((e : Int) + 1 + 1) = c := by omega
  have g : ∀ u v : Int, 2 * u = 2 * v → u = v := by intros; omega
  apply g
  rw [key, hs]
  have e1 : ∀ w S : Int, 2 * (c * (3 * r + w) - (S - c * (1 + u + v) + p * t)) = c * (3 * (2 * r) + 2 * w + 2 + 2 * u + 2 * v) - 2 * S - 2 * (p * t) := by intros; grind
  rw [e1, t3, t4, t5]
  clear key t1 t2 t3 t4 t5 hc hs g e1
  grind
end BookCrossing.Ratio.Shifted
