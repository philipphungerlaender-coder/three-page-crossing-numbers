import BookCrossing.Every.Sums
/-! One page of a drawing with the vertices `0, …, n - 1` in this order: `g a b = 1` if the edge between `a < b` is on this page, and `0` otherwise.
The numbers `L g n a b` count the vertices on the left side of the edge `a b` if the page `g` is drawn above the spine and all other edges below. -/
namespace BookCrossing.Every

/-- edges from `a` to vertices behind `b` -/
def R (g : Nat → Nat → Nat) (n a b : Nat) : Nat := sumN (n - 1 - b) fun j => g a (b + 1 + j)
/-- edges from `b` to vertices before `a` -/
def U (g : Nat → Nat → Nat) (a b : Nat) : Nat := sumN a fun r => g r b
def L (g : Nat → Nat → Nat) (n a b : Nat) : Nat := R g n a b + U g a b + (1 - g a b) * (b - a - 1)
/-- number of vertices outside the interval from `a` to `b` -/
def out (n a b : Nat) : Nat := a + (n - 1 - b)

theorem bit_cases {x : Nat} (h : x ≤ 1) : x = 0 ∨ x = 1 := by omega

/-! ## Two rearrangements -/
/-- For a sequence of zeros and ones, the numbers `ones behind j` for the ones and `j + ones behind j` for the zeros are `0, …, l - 1` in some order. -/
theorem row_bij (s : Nat → Nat) (hs : ∀ j, s j ≤ 1) : ∀ (l : Nat) (f : Nat → Nat), sumN l (fun j => f (sumN (l - 1 - j) (fun t => s (j + 1 + t)) + (1 - s j) * j)) = sumN l f
  | 0, _ => rfl
  | l + 1, f => by
    have e : ∀ j, j < l → sumN (l + 1 - 1 - j) (fun t => s (j + 1 + t)) = sumN (l - 1 - j) (fun t => s (j + 1 + t)) + s l := by
      intro j hj
      rw [show l + 1 - 1 - j = (l - 1 - j) + 1 by omega]
      show _ + s (j + 1 + (l - 1 - j)) = _
      rw [show j + 1 + (l - 1 - j) = l by omega]
    show (sumN l fun j => f (sumN (l + 1 - 1 - j) (fun t => s (j + 1 + t)) + (1 - s j) * j)) + f (sumN (l + 1 - 1 - l) (fun t => s (l + 1 + t)) + (1 - s l) * l) = _
    rw [show l + 1 - 1 - l = 0 by omega, sumN_congr fun j hj => by rw [e j hj]]
    rcases bit_cases (hs l) with h | h
    · rw [h]
      have := row_bij s hs l f
      simp only [Nat.add_zero, sumN, Nat.zero_add, Nat.sub_zero, Nat.one_mul]
      rw [this]
    · rw [h, sumN_first]
      have := row_bij s hs l fun x => f (x + 1)
      rw [← this]
      simp only [sumN, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      rw [Nat.add_comm]
      congr 1
      exact sumN_congr fun j _ => by congr 1; omega
/-- The numbers `ones before j` for the ones and `ones before j + entries behind j` for the zeros are `0, …, l - 1` in some order. -/
theorem col_bij : ∀ (l : Nat) (s : Nat → Nat) (f : Nat → Nat), (∀ j, s j ≤ 1) → sumN l (fun j => f (sumN j s + (1 - s j) * (l - 1 - j))) = sumN l f
  | 0, _, _, _ => rfl
  | l + 1, s, f, hs => by
    rw [sumN_first]
    have e : ∀ j, f (sumN (j + 1) s + (1 - s (j + 1)) * (l + 1 - 1 - (j + 1))) = f (s 0 + (sumN j (fun i => s (i + 1)) + (1 - s (j + 1)) * (l - 1 - j))) := by
      intro j
      rw [sumN_first, show l + 1 - 1 - (j + 1) = l - 1 - j by omega, Nat.add_assoc]
    rw [sumN_congr fun j _ => e j]
    have ih := col_bij l (fun i => s (i + 1)) (fun x => f (s 0 + x)) fun j => hs _
    rw [ih]
    rcases bit_cases (hs 0) with h | h
    · rw [h]
      simp only [sumN, Nat.zero_add, Nat.sub_zero, Nat.one_mul, Nat.add_sub_cancel]
      rw [Nat.add_comm]
    · rw [h, sumN_first]
      simp only [sumN, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      congr 1
      exact sumN_congr fun j _ => by rw [Nat.add_comm]
theorem count_lt (i : Nat) : ∀ l, sumN l (fun j => if j < i then 1 else 0) = min l i
  | 0 => by simp [sumN]
  | l + 1 => by
    simp only [sumN, count_lt i l]
    split <;> omega

/-! ## Two inequalities -/
/-- one column of the first inequality -/
theorem col_loss (i : Nat) : ∀ (l : Nat) (s : Nat → Nat), (∀ j, s j ≤ 1) → sumN l (fun a => min (sumN a s) (i - (1 - s a) * (l - 1 - a))) ≤ sumN l fun a => s a * min (l - 1 - a) i
  | 0, _, _ => Nat.le_refl _
  | l + 1, s, hs => by
    rw [sumN_first, sumN_first]
    have ih := col_loss i l (fun j => s (j + 1)) fun j => hs _
    have hb := col_bij l (fun j => s (j + 1)) (fun x => if x < i then 1 else 0) fun j => hs _
    rw [count_lt] at hb
    have e1 : sumN l (fun a => min (sumN (a + 1) s) (i - (1 - s (a + 1)) * (l + 1 - 1 - (a + 1)))) =
        sumN l fun a => min (s 0 + sumN a fun j => s (j + 1)) (i - (1 - s (a + 1)) * (l - 1 - a)) := by
      refine sumN_congr fun a _ => ?_
      rw [sumN_first, show l + 1 - 1 - (a + 1) = l - 1 - a by omega]
    have e2 : sumN l (fun a => s (a + 1) * min (l + 1 - 1 - (a + 1)) i) = sumN l fun a => s (a + 1) * min (l - 1 - a) i := by
      refine sumN_congr fun a _ => ?_
      rw [show l + 1 - 1 - (a + 1) = l - 1 - a by omega]
    rw [e1, e2]
    show min 0 _ + _ ≤ _
    rw [Nat.zero_min, Nat.zero_add]
    rcases bit_cases (hs 0) with h | h
    · rw [h]
      simp only [Nat.zero_add, Nat.zero_mul]
      exact ih
    · rw [h]
      have h1 : sumN l (fun a => min (1 + sumN a fun j => s (j + 1)) (i - (1 - s (a + 1)) * (l - 1 - a))) ≤
          sumN l (fun a => min (sumN a fun j => s (j + 1)) (i - (1 - s (a + 1)) * (l - 1 - a))) + sumN l fun a => if (sumN a fun j => s (j + 1)) + (1 - s (a + 1)) * (l - 1 - a) < i then 1 else 0 := by
        rw [← sumN_add]
        refine sumN_le fun a _ => ?_
        generalize (sumN a fun j => s (j + 1)) = u
        generalize (1 - s (a + 1)) * (l - 1 - a) = v
        split <;> omega
      rw [hb] at h1
      rw [show l + 1 - 1 - 0 = l by omega, Nat.one_mul]
      omega

section
variable {g : Nat → Nat → Nat} (hg : ∀ a b, g a b ≤ 1) (n i : Nat)
include hg
/-- summation over a row of `R + [no edge] (b - a - 1)` instead of the length -/
theorem rows (f : Nat → Nat → Nat) : t2 n (fun a b => f a (R g n a b + (1 - g a b) * (b - a - 1))) = t2 n fun a b => f a (b - a - 1) := by
  rw [t2_rows, t2_rows]
  refine sumN_congr fun a ha => ?_
  have h := row_bij (fun j => g a (a + 1 + j)) (fun j => hg _ _) (n - 1 - a) (f a)
  rw [show (sumN (n - 1 - a) fun j => f a (a + 1 + j - a - 1)) = sumN (n - 1 - a) (f a) from sumN_congr fun j _ => by congr 1; omega, ← h]
  refine sumN_congr fun j hj => ?_
  congr 2
  · unfold R
    rw [show n - 1 - (a + 1 + j) = n - 1 - a - 1 - j by omega]
    exact sumN_congr fun t _ => by congr 1; omega
  · congr 1; omega
/-- summation over a column -/
theorem cols (f : Nat → Nat → Nat) : t2 n (fun a b => f b (U g a b + (1 - g a b) * (b - a - 1))) = t2 n fun a b => f b a := by
  refine sumN_congr fun b _ => ?_
  rw [← col_bij b (fun a => g a b) (f b) fun a => hg _ _]
  refine sumN_congr fun a _ => ?_
  show f b (U g a b + (1 - g a b) * (b - a - 1)) = f b (U g a b + (1 - g a b) * (b - 1 - a))
  rw [show b - a - 1 = b - 1 - a by omega]

/-- First inequality: compared with the empty page, the levels below `i` lose at most `min (b - a - 1) i` for every edge. -/
theorem first_bound : t2 n (fun a b => i - (b - a - 1)) ≤ t2 n (fun a b => i - L g n a b) + t2 n fun a b => g a b * min (b - a - 1) i := by
  rw [← rows hg n fun _ x => i - x]
  have h1 : t2 n (fun a b => i - (R g n a b + (1 - g a b) * (b - a - 1))) ≤ t2 n (fun a b => i - L g n a b) + t2 n fun a b => min (U g a b) (i - (1 - g a b) * (b - a - 1)) := by
    rw [← t2_add]
    refine t2_le fun a b _ _ => ?_
    unfold L
    generalize R g n a b = x
    generalize U g a b = y
    generalize (1 - g a b) * (b - a - 1) = z
    omega
  have h2 : t2 n (fun a b => min (U g a b) (i - (1 - g a b) * (b - a - 1))) ≤ t2 n fun a b => g a b * min (b - a - 1) i := by
    refine sumN_le fun b _ => ?_
    have h := col_loss i b (fun a => g a b) fun a => hg _ _
    have e1 : (sumN b fun a => min (U g a b) (i - (1 - g a b) * (b - a - 1))) = sumN b fun a => min (sumN a fun r => g r b) (i - (1 - g a b) * (b - 1 - a)) :=
      sumN_congr fun a _ => by rw [show b - a - 1 = b - 1 - a by omega]; rfl
    have e2 : (sumN b fun a => g a b * min (b - a - 1) i) = sumN b fun a => g a b * min (b - 1 - a) i := sumN_congr fun a _ => by rw [show b - a - 1 = b - 1 - a by omega]
    rw [e1, e2]; exact h
  omega

theorem R_le (a b : Nat) : R g n a b ≤ n - 1 - b := by
  have h := sumN_le (n := n - 1 - b) (F := fun j => g a (b + 1 + j)) (G := fun _ => 1) fun j _ => hg _ _
  rw [sumN_const, Nat.mul_one] at h; exact h
theorem U_le (a b : Nat) : U g a b ≤ a := by
  have h := sumN_le (n := a) (F := fun r => g r b) (G := fun _ => 1) fun j _ => hg _ _
  rw [sumN_const, Nat.mul_one] at h; exact h

omit hg in
/-- the sum for the full page, in two ways -/
theorem full_rows : t2 n (fun a b => i - (b - a - 1 + a)) = t2 n fun a b => i - out n a b := by
  rw [t2_rows, t2_rows]
  refine sumN_congr fun a _ => ?_
  rw [← sumN_rev]
  refine sumN_congr fun j hj => ?_
  unfold out; omega
/-- Second inequality: every edge that is missing in the page increases the levels below `i`. -/
theorem second_bound (hi : i + 2 ≤ n) : t2 n (fun a b => i - out n a b) + t2 n (fun a b => (1 - g a b) * (i - out n a b)) ≤ t2 n fun a b => i - L g n a b := by
  have h1 := rows hg n fun a x => i - (x + a)
  have h2 := cols hg n fun b x => i - (n - 1 - b) - x
  rw [full_rows] at h1
  have e : t2 n (fun a b => i - (n - 1 - b) - a) = t2 n fun a b => i - out n a b := t2_congr fun a b _ _ => by unfold out; omega
  rw [e] at h2
  have h3 : t2 n (fun a b => i - (R g n a b + (1 - g a b) * (b - a - 1) + a)) + t2 n (fun a b => i - (n - 1 - b) - (U g a b + (1 - g a b) * (b - a - 1))) ≤
      t2 n (fun a b => i - L g n a b) + t2 n fun a b => g a b * (i - out n a b) := by
    rw [← t2_add, ← t2_add]
    refine t2_le fun a b hab hb => ?_
    have hR := R_le hg n a b
    have hU := U_le hg a b
    unfold L out
    generalize R g n a b = x at *
    generalize U g a b = y at *
    rcases bit_cases (hg a b) with h | h
    · rw [h]; simp only [Nat.sub_zero, Nat.one_mul, Nat.zero_mul]; omega
    · rw [h]; simp only [Nat.sub_self, Nat.zero_mul, Nat.one_mul]; omega
  have h4 : t2 n (fun a b => i - out n a b) = t2 n (fun a b => (1 - g a b) * (i - out n a b)) + t2 n fun a b => g a b * (i - out n a b) := by
    rw [← t2_add]
    refine t2_congr fun a b _ _ => ?_
    rcases bit_cases (hg a b) with h | h <;> rw [h] <;> simp
  rw [h1, h2] at h3
  omega
end
end BookCrossing.Every
