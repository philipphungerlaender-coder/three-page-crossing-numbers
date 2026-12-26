import BookCrossing.Check.Blocks
/-! Drawings of `K_{m,n}` for `m = 3 a + 1` with fewer crossings than the construction of de Klerk, Pasechnik and Salazar, for all large `n`.

The first part is divided into seven blocks with `a - 1, 1, 1, a - 1, 1, a - 1, 1` vertices. The second part has vertices of five types. Three of them have pairwise no crossings and
together give as many crossings as the construction, the other two differ from one of these types in one edge. Here `d = a - 1`. -/
namespace BookCrossing.One
open BookCrossing BookCrossing.Check BookCrossing.Num BookCrossing.Blocks

/-- the blocks with `d` vertices; the other ones have one vertex -/
def big (I : Nat) : Bool := I == 0 || I == 3 || I == 5
/-- sizes of the blocks -/
def k (d : Nat) (I : Nat) : Nat := bif big I then d else 1
/-- block of a vertex -/
def blk (d i : Nat) : Nat := if i < d then 0 else if i < d + 1 then 1 else if i < d + 2 then 2 else if i < 2 * d + 2 then 3 else if i < 2 * d + 3 then 4 else if i < 3 * d + 3 then 5 else 6
/-- the gap of a type: number of blocks before it -/
def G (x : Nat) : Nat := [2, 5, 5, 6, 6].getD x 6
/-- page of the edges of a type to a block -/
def tab (x I : Nat) : Fin 3 := ([[1, 0, 0, 2, 2, 0, 1], [2, 2, 0, 0, 1, 1, 2], [2, 0, 0, 0, 1, 1, 2], [0, 0, 0, 1, 1, 2, 2], [0, 0, 1, 1, 1, 2, 2]].getD x []).getD I 0
def T (d : Nat) : Nat := tri d
/-- number of crossings of two vertices of the same type -/
def c (d : Nat) : Nat := 3 * T d + 4 * d + 1
/-- the drawing with given multiplicities of the five types -/
def mult (x0 x1 x2 x3 x4 : Nat) : List (Nat × Nat) := [(0, x0), (1, x1), (2, x2), (3, x3), (4, x4)]
def plan (d : Nat) (L : List (Nat × Nat)) : Plan (3 * d + 4) where
  c := 5
  gap x := off (k d) (G x)
  pg x i := tab x (blk d i)
  W := spread L

theorem off_seven (d : Nat) : off (k d) 7 = 3 * d + 4 := by
  simp [off, sumN, k, big]; omega
theorem blk_off (d : Nat) : ∀ I, I < 7 → ∀ t, t < k d I → blk d (off (k d) I + t) = I := by
  intro I hI t ht
  rcases (by omega : I = 0 ∨ I = 1 ∨ I = 2 ∨ I = 3 ∨ I = 4 ∨ I = 5 ∨ I = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [off, sumN, k, big] at ht ⊢ <;> unfold blk <;> (repeat' split) <;> omega
theorem cost_eq (d x y : Nat) : (if x ≤ y then cnt (3 * d + 4) (off (k d) (G x)) (off (k d) (G y)) (fun i => (tab x (blk d i)).val) (fun i => (tab y (blk d i)).val)
    else cnt (3 * d + 4) (off (k d) (G y)) (off (k d) (G x)) (fun i => (tab y (blk d i)).val) (fun i => (tab x (blk d i)).val)) =
    if x ≤ y then bcost 7 (G x) (G y) (k d) (fun I => (tab x I).val) (fun I => (tab y I).val) else bcost 7 (G y) (G x) (k d) (fun I => (tab y I).val) (fun I => (tab x I).val) := by
  rw [← off_seven]
  have h : ∀ x y, cnt (off (k d) 7) (off (k d) (G x)) (off (k d) (G y)) (fun i => (tab x (blk d i)).val) (fun i => (tab y (blk d i)).val) =
      bcost 7 (G x) (G y) (k d) (fun I => (tab x I).val) (fun I => (tab y I).val) := fun x y =>
    cnt_blocks 7 (k d) _ _ _ _ (fun I hI t ht => by show (tab x (blk d _)).val = _; rw [blk_off d I hI t ht]) (fun I hI t ht => by show (tab y (blk d _)).val = _; rw [blk_off d I hI t ht])
  split
  · exact h x y
  · exact h y x

/-! ### The costs as polynomials in `d` -/
/-- coefficients of `1`, `d`, `d ^ 2` and `tri d` -/
def cf (r G H : Nat) (p q : Nat → Nat) : Nat := sumN 7 fun I => sumN 7 fun J =>
  bif p I == q J then (bif Nat.beq I J then (bif big I && r == 3 then 1 else 0) else bif K G H I J then (bif r == (bif big I then 1 else 0) + (bif big J then 1 else 0) then 1 else 0) else 0) else 0
theorem sum4 (x y z : Nat) (a b c e : Nat → Nat) : ∀ n, sumN n (fun i => a i + b i * x + c i * y + e i * z) = sumN n a + sumN n b * x + sumN n c * y + sumN n e * z
  | 0 => by simp [sumN]
  | n + 1 => by simp only [sumN, sum4 x y z a b c e n, Nat.add_mul]; omega
theorem bcost_poly (d G H : Nat) (p q : Nat → Nat) : bcost 7 G H (k d) p q = cf 0 G H p q + cf 1 G H p q * d + cf 2 G H p q * (d * d) + cf 3 G H p q * tri d := by
  unfold bcost cf
  rw [← sum4]
  apply sumN_congr; intro I _
  rw [← sum4]
  apply sumN_congr; intro J _
  unfold k
  cases p I == q J
  · simp
  · cases h : Nat.beq I J
    · cases K G H I J
      · simp
      · cases big I <;> cases big J <;> simp
    · cases big I
      · simp; rfl
      · simp
/-- the coefficients: `c d` on the diagonal, `c d - (d + 1)` for two different types in the same gap, `d` or `1` for four further pairs -/
def co (x y r : Nat) : Nat := (((([[[1, 4, 0, 3], [0, 0, 0, 0], [0, 1, 0, 0], [0, 1, 0, 0], [0, 0, 0, 0]],
  [[0, 0, 0, 0], [1, 4, 0, 3], [0, 3, 0, 3], [0, 0, 0, 0], [0, 0, 0, 0]],
  [[0, 1, 0, 0], [0, 3, 0, 3], [1, 4, 0, 3], [1, 0, 0, 0], [0, 0, 0, 0]],
  [[0, 1, 0, 0], [0, 0, 0, 0], [1, 0, 0, 0], [1, 4, 0, 3], [0, 3, 0, 3]],
  [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 3, 0, 3], [1, 4, 0, 3]]] : List (List (List Nat))).getD x []).getD y []).getD r 0)
theorem cf_co : ∀ x, x < 5 → ∀ y, y < 5 → ∀ r, r < 4 → (if x ≤ y then cf r (G x) (G y) (fun I => (tab x I).val) (fun I => (tab y I).val)
    else cf r (G y) (G x) (fun I => (tab y I).val) (fun I => (tab x I).val)) = co x y r := by decide +kernel
/-- crossings of two vertices of the types `x` and `y` -/
def M (d x y : Nat) : Nat := co x y 0 + co x y 1 * d + co x y 2 * (d * d) + co x y 3 * tri d
theorem cost_M (d : Nat) (L : List (Nat × Nat)) {x y : Nat} (hx : x < 5) (hy : y < 5) : (plan d L).cost x y = M d x y := by
  show (if x ≤ y then cnt (3 * d + 4) (off (k d) (G x)) (off (k d) (G y)) (fun i => (tab x (blk d i)).val) (fun i => (tab y (blk d i)).val)
    else cnt (3 * d + 4) (off (k d) (G y)) (off (k d) (G x)) (fun i => (tab y (blk d i)).val) (fun i => (tab x (blk d i)).val)) = _
  have h := cf_co x hx y hy
  rw [cost_eq]
  unfold M
  rw [← h 0 (by decide), ← h 1 (by decide), ← h 2 (by decide), ← h 3 (by decide)]
  split <;> exact bcost_poly d _ _ _ _

/-! ### The drawings -/
theorem plan_length (d x0 x1 x2 x3 x4 : Nat) : (plan d (mult x0 x1 x2 x3 x4)).W.length = x0 + x1 + x2 + x3 + x4 := by
  show (spread _).length = _
  rw [spread_length]
  simp only [mult, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
theorem plan_ok (d x0 x1 x2 x3 x4 : Nat) (h : 0 < x0 + x1 + x2 + x3 + x4) : (plan d (mult x0 x1 x2 x3 x4)).Ok where
  pos := by rw [plan_length]; exact h
  lt x hx := by
    have h := mem_spread hx
    simp only [mult, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    show x < 5
    omega
  mono y hy x hxy := by
    have key : ∀ y, y < 5 → ∀ x, x < y → G x ≤ G y := by decide
    exact off_le (k d) (key y hy x hxy)
/-- the double sum of the costs -/
def V (d x0 x1 x2 x3 x4 : Nat) : Nat := c d * (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4) + 6 * (T d + d) * (x1 * x2 + x3 * x4) + 2 * d * (x0 * (x2 + x3)) + 2 * (x2 * x3)
theorem plan_value (d x0 x1 x2 x3 x4 : Nat) : dsum (plan d (mult x0 x1 x2 x3 x4)).Co (plan d (mult x0 x1 x2 x3 x4)).W = V d x0 x1 x2 x3 x4 := by
  show dsum (plan d (mult x0 x1 x2 x3 x4)).Co (spread (mult x0 x1 x2 x3 x4)) = _
  rw [dsum_spread]
  have e : ∀ x y : Nat, x < 5 → y < 5 → (plan d (mult x0 x1 x2 x3 x4)).Co x y = (M d x y : Int) := fun x y hx hy => congrArg Int.ofNat (cost_M d _ hx hy)
  generalize (plan d (mult x0 x1 x2 x3 x4)).Co = F at *
  simp only [mult, lsum]
  rw [e 0 0 (by decide) (by decide), e 0 1 (by decide) (by decide), e 0 2 (by decide) (by decide), e 0 3 (by decide) (by decide), e 0 4 (by decide) (by decide),
    e 1 0 (by decide) (by decide), e 1 1 (by decide) (by decide), e 1 2 (by decide) (by decide), e 1 3 (by decide) (by decide), e 1 4 (by decide) (by decide),
    e 2 0 (by decide) (by decide), e 2 1 (by decide) (by decide), e 2 2 (by decide) (by decide), e 2 3 (by decide) (by decide), e 2 4 (by decide) (by decide),
    e 3 0 (by decide) (by decide), e 3 1 (by decide) (by decide), e 3 2 (by decide) (by decide), e 3 3 (by decide) (by decide), e 3 4 (by decide) (by decide),
    e 4 0 (by decide) (by decide), e 4 1 (by decide) (by decide), e 4 2 (by decide) (by decide), e 4 3 (by decide) (by decide), e 4 4 (by decide) (by decide)]
  simp only [M, co, List.getD_cons_zero, List.getD_cons_succ]
  unfold V c T
  generalize tri d = t at *
  push_cast
  grind
/-- the number of crossings if every type `x` occurs `x_i` times -/
theorem crossings_mult (d x0 x1 x2 x3 x4 : Nat) (h : 0 < x0 + x1 + x2 + x3 + x4) :
    2 * crossings ((plan d (mult x0 x1 x2 x3 x4)).drawing (x0 + x1 + x2 + x3 + x4)) + c d * (x0 + x1 + x2 + x3 + x4) = V d x0 x1 x2 x3 x4 := by
  have h1 := Plan.crossings_eq (P := plan d (mult x0 x1 x2 x3 x4)) (Nat.succ_pos _) (plan_ok d x0 x1 x2 x3 x4 h)
  have h2 := dsum_eq_pairs (plan d (mult x0 x1 x2 x3 x4)).Co (fun x y => by unfold Plan.Co; rw [Plan.cost_symm]) (plan d (mult x0 x1 x2 x3 x4)).W
  have h3 : lsum (fun a => (plan d (mult x0 x1 x2 x3 x4)).Co a a) (plan d (mult x0 x1 x2 x3 x4)).W = (c d : Int) * (x0 + x1 + x2 + x3 + x4 : Nat) := by
    rw [lsum_congr (G := fun _ => (c d : Int)), lsum_const, plan_length]
    intro a ha
    have ha5 : a < 5 := (plan_ok d x0 x1 x2 x3 x4 h).lt a ha
    refine congrArg Int.ofNat ((cost_M d _ ha5 ha5).trans ?_)
    unfold M c T
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4) with rfl | rfl | rfl | rfl | rfl <;> simp [co] <;> omega
  rw [h3, plan_value, ← h1] at h2
  rw [plan_length] at h2
  have h4 : ((c d * (x0 + x1 + x2 + x3 + x4) : Nat) : Int) = (c d : Int) * (x0 + x1 + x2 + x3 + x4 : Nat) := Int.natCast_mul _ _
  rw [← h4] at h2
  omega
end BookCrossing.One
