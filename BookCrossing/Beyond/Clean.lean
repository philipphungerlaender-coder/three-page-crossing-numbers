import BookCrossing.Beyond.Pieces
/-! We delete some edges on every page, so that all edges at a vertex go to the same piece. If there are not too many crossings, then we lose only few edges. -/
namespace BookCrossing.Beyond
open BookCrossing.Every BookCrossing.Order

/-- All edges at the position `x` end in the piece `J x`, which is not the piece of `x`. -/
structure Clean (L S : Nat) (J : Nat → Nat) (G : Nat → Nat → Nat) : Prop extends Page L G where
  piece : ∀ x y, G x y = 1 → y / S = J x ∧ x / S ≠ y / S

theorem t2_eq (n : Nat) (F : Nat → Nat → Nat) : t2 n F = N2 n fun a b => if a < b then F a b else 0 := by
  rw [N2_comm]
  exact sumN_congr fun b hb => (sumN_lt (fun a => F a b) b n (Nat.le_of_lt hb)).symm
/-- the square of a sum -/
theorem sq_sum {f : Nat → Nat} {S : Nat} (hf : ∀ x, f x ≤ S) : ∀ n, sumN n f * sumN n f ≤ S * sumN n f + 2 * t2 n fun a b => f a * f b
  | 0 => by simp [sumN]
  | n + 1 => by
    have ih := sq_sum hf n
    have h1 := Nat.mul_le_mul_right (f n) (hf n)
    rw [t2_succ, sumN_mul_right]
    simp only [sumN]
    grind
theorem sq_bound {M S X h : Nat} (h1 : M * M ≤ S * M + 2 * X) : h * M ≤ h * (2 * S) + h * h + 4 * X := by
  rcases Nat.le_total M (2 * S) with h2 | h2
  · have := Nat.mul_le_mul_left h h2; omega
  · have h3 := Nat.mul_le_mul_right M h2
    have h4 : 2 * S * M = 2 * (S * M) := Nat.mul_assoc _ _ _
    rcases Nat.le_total M h with h5 | h5
    · have := Nat.mul_le_mul_left h h5; omega
    · have := Nat.mul_le_mul_right M h5; omega
/-- a sum over all positions as a sum over the pieces -/
theorem sum_pieces {L P S : Nat} (hL : L = P * S) (F : Nat → Nat → Nat) : sumN L (fun y => F (y / S) y) = sumN P fun B => sumN L fun y => if y / S = B then F B y else 0 := by
  rw [sumN_comm]
  refine sumN_congr fun y hy => ?_
  have h := sum_single (fun B => F B y) (y / S) P
  rw [h, ite_eq_left]
  subst hL
  rw [Nat.mul_comm] at hy
  exact Nat.div_lt_of_lt_mul hy
theorem deg_le {L S : Nat} {G : Nat → Nat → Nat} (hG : Page L G) (hS : 0 < S) (x j : Nat) : deg L S G x j ≤ S := by
  refine Nat.le_trans (sumN_le fun y _ => ?_) (count_interval L (j * S) S)
  by_cases h : y / S = j
  · rw [ite_eq_left h, ite_eq_left]
    · exact hG.le x y
    · have h1 := (Nat.div_eq_iff hS).1 h
      omega
  · rw [ite_eq_right h]; exact Nat.zero_le _

section
variable (L S P : Nat) (G : Nat → Nat → Nat)
def other (x j : Nat) : Nat := if j = x / S then 0 else deg L S G x j
/-- the piece with the largest number of edges from `x` -/
def main (x : Nat) : Nat := argmax (other L S G x) P
/-- the edges that we keep -/
def clean (x y : Nat) : Nat := if G x y = 1 ∧ y / S = main L S P G x ∧ x / S = main L S P G y ∧ x / S ≠ y / S then 1 else 0
/-- the edges inside of a piece -/
def same (x y : Nat) : Nat := if x / S = y / S then G x y else 0
/-- the edges from `x` to the wrong pieces -/
def minor (x y : Nat) : Nat := if x / S ≠ y / S ∧ y / S ≠ main L S P G x then G x y else 0
end

section
variable {L S P : Nat} {G : Nat → Nat → Nat} (hG : Page L G)
include hG
theorem clean_clean : Clean L S (main L S P G) (clean L S P G) where
  le x y := by unfold clean; split <;> omega
  symm x y := by
    unfold clean
    rw [hG.symm x y]
    by_cases h : G y x = 1 ∧ y / S = main L S P G x ∧ x / S = main L S P G y ∧ x / S ≠ y / S
    · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.2.1, h.2.1, Ne.symm h.2.2.2⟩]
    · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.1, h'.2.2.1, h'.2.1, Ne.symm h'.2.2.2⟩]
  rng x y h := by
    unfold clean at h
    split at h
    · rename_i h1; exact hG.rng x y h1.1
    · omega
  piece x y h := by
    unfold clean at h
    split at h
    · rename_i h1; exact ⟨h1.2.1, h1.2.2.2⟩
    · omega
omit hG in
theorem clean_le (x y : Nat) : clean L S P G x y ≤ G x y := by
  unfold clean
  split
  · rename_i h; omega
  · exact Nat.zero_le _
/-- the edges that we lose -/
theorem lost_edges : N2 L G ≤ N2 L (clean L S P G) + N2 L (same S G) + 2 * N2 L (minor L S P G) := by
  rw [Nat.two_mul]
  have e : N2 L (minor L S P G) + N2 L (minor L S P G) = N2 L fun x y => minor L S P G x y + minor L S P G y x := by
    rw [N2_add L (minor L S P G) fun x y => minor L S P G y x, ← N2_comm]
  rw [e, ← N2_add, ← N2_add]
  refine N2_le fun x y _ _ => ?_
  have h1 := hG.le x y
  have h2 := hG.symm x y
  unfold clean same minor
  by_cases c1 : x / S = y / S
  · rw [ite_eq_left (c := x / S = y / S) c1]; omega
  · by_cases c2 : y / S = main L S P G x
    · by_cases c3 : x / S = main L S P G y
      · rcases bit_cases h1 with h | h
        · omega
        · rw [ite_eq_left ⟨h, c2, c3, c1⟩]; omega
      · rw [ite_eq_left (c := y / S ≠ x / S ∧ x / S ≠ main L S P G y) ⟨Ne.symm c1, c3⟩]; omega
    · rw [ite_eq_left (c := x / S ≠ y / S ∧ y / S ≠ main L S P G x) ⟨c1, c2⟩]; omega
omit hG in
/-- the edges from the piece `i` to the piece `B`, for the vertices with the main piece `A` -/
def group (L S P : Nat) (G : Nat → Nat → Nat) (i A B : Nat) : Nat := sumN L fun x => if x / S = i ∧ main L S P G x = A ∧ B ≠ i ∧ B ≠ A then deg L S G x B else 0
omit hG in
theorem minor_groups (hL : L = P * S) (hP : 0 < P) : N2 L (minor L S P G) = sumN P fun i => sumN P fun A => sumN P fun B => group L S P G i A B := by
  have e1 : ∀ x, x < L → (sumN L fun y => minor L S P G x y) = sumN P fun B => if B ≠ x / S ∧ B ≠ main L S P G x then deg L S G x B else 0 := by
    intro x _
    have h := sum_pieces hL fun B y => if B ≠ x / S ∧ B ≠ main L S P G x then G x y else 0
    refine Eq.trans (sumN_congr fun y _ => ?_) (Eq.trans h (sumN_congr fun B _ => ?_))
    · unfold minor
      by_cases c : x / S ≠ y / S ∧ y / S ≠ main L S P G x
      · rw [ite_eq_left c, ite_eq_left ⟨Ne.symm c.1, c.2⟩]
      · rw [ite_eq_right c, ite_eq_right fun h' => c ⟨Ne.symm h'.1, h'.2⟩]
    · by_cases c : B ≠ x / S ∧ B ≠ main L S P G x
      · rw [ite_eq_left c]
        exact sumN_congr fun y _ => by rw [ite_eq_left c]
      · rw [ite_eq_right c]
        exact (sumN_congr fun y _ => by rw [ite_eq_right c]; split <;> rfl).trans (sumN_zero L)
  unfold N2
  rw [sumN_congr e1]
  have e2 : ∀ x, x < L → (sumN P fun B => if B ≠ x / S ∧ B ≠ main L S P G x then deg L S G x B else 0) =
      sumN P fun i => sumN P fun A => sumN P fun B => if x / S = i ∧ main L S P G x = A ∧ B ≠ i ∧ B ≠ A then deg L S G x B else 0 := by
    intro x hx
    have h1 := sum_single (fun i => sumN P fun A => sumN P fun B => if main L S P G x = A ∧ B ≠ i ∧ B ≠ A then deg L S G x B else 0) (x / S) P
    have h2 := sum_single (fun A => sumN P fun B => if B ≠ x / S ∧ B ≠ A then deg L S G x B else 0) (main L S P G x) P
    rw [ite_eq_left (by subst hL; rw [Nat.mul_comm] at hx; exact Nat.div_lt_of_lt_mul hx)] at h1
    rw [ite_eq_left (show main L S P G x < P from argmax_lt _ P hP)] at h2
    refine Eq.trans h2.symm (Eq.trans ?_ (Eq.trans h1.symm ?_))
    · refine sumN_congr fun A _ => ?_
      by_cases c : main L S P G x = A
      · rw [ite_eq_left c]
        refine sumN_congr fun B _ => ?_
        by_cases c' : B ≠ x / S ∧ B ≠ A
        · rw [ite_eq_left c', ite_eq_left ⟨c, c'⟩]
        · rw [ite_eq_right c', ite_eq_right fun h => c' h.2]
      · rw [ite_eq_right c]
        exact ((sumN_congr fun B _ => ite_eq_right fun h => c h.1).trans (sumN_zero P)).symm
    · refine sumN_congr fun i _ => ?_
      by_cases c : x / S = i
      · rw [ite_eq_left c]
        refine sumN_congr fun A _ => sumN_congr fun B _ => ?_
        by_cases c' : main L S P G x = A ∧ B ≠ i ∧ B ≠ A
        · rw [ite_eq_left c', ite_eq_left ⟨c, c'⟩]
        · rw [ite_eq_right c', ite_eq_right fun h => c' h.2]
      · rw [ite_eq_right c]
        exact ((sumN_congr fun A _ => (sumN_congr fun B _ => ite_eq_right fun h => c h.1).trans (sumN_zero P)).trans (sumN_zero P)).symm
  rw [sumN_congr e2, sumN_comm]
  refine sumN_congr fun i _ => ?_
  rw [sumN_comm]
  refine sumN_congr fun A _ => ?_
  rw [sumN_comm]
  rfl
theorem group_bound (hS : 0 < S) {i A B : Nat} (hB : B < P) (h : Nat) : h * group L S P G i A B ≤ h * (2 * S) + h * h + 4 * X G L := by
  have zero : (∀ x, (if x / S = i ∧ main L S P G x = A ∧ B ≠ i ∧ B ≠ A then deg L S G x B else 0) = 0) → h * group L S P G i A B ≤ h * (2 * S) + h * h + 4 * X G L := fun h1 => by
    unfold group
    rw [sumN_congr fun x _ => h1 x, sumN_zero]; exact Nat.zero_le _
  by_cases c1 : B = i
  · exact zero fun x => ite_eq_right fun h' => h'.2.2.1 c1
  by_cases c2 : B = A
  · exact zero fun x => ite_eq_right fun h' => h'.2.2.2 c2
  have key : ∀ x, x / S = i → main L S P G x = A → deg L S G x B ≤ other L S G x A := by
    intro x h1 h2
    have h3 := le_argmax (other L S G x) P B hB
    rw [show argmax (other L S G x) P = A from h2] at h3
    refine Nat.le_trans (Nat.le_of_eq ?_) h3
    unfold other
    rw [ite_eq_right (by omega)]
  by_cases c3 : A = i
  · refine zero fun x => ?_
    by_cases c : x / S = i ∧ main L S P G x = A ∧ B ≠ i ∧ B ≠ A
    · rw [ite_eq_left c]
      have h1 := key x c.1 c.2.1
      unfold other at h1
      rw [ite_eq_left (by omega)] at h1
      omega
    · exact ite_eq_right c
  have key' : ∀ x, x / S = i → main L S P G x = A → deg L S G x B ≤ deg L S G x A := by
    intro x h1 h2
    have h3 := key x h1 h2
    unfold other at h3
    rw [ite_eq_right (by omega)] at h3
    exact h3
  apply sq_bound
  have h1 := sq_sum (f := fun x => if x / S = i ∧ main L S P G x = A ∧ B ≠ i ∧ B ≠ A then deg L S G x B else 0) (S := S) (fun x => by
    show (if _ then _ else _) ≤ S
    split
    · exact deg_le hG hS x B
    · exact Nat.zero_le _) L
  refine Nat.le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_left 2 ?_) _)
  rw [t2_eq]
  rcases (by omega : ((i < A ∧ A < B) ∨ (A < B ∧ B < i) ∨ (B < i ∧ i < A)) ∨ ((i < B ∧ B < A) ∨ (B < A ∧ A < i) ∨ (A < i ∧ i < B))) with h2 | h2
  · refine Nat.le_trans (N2_le fun x x' _ _ => ?_) (cross_pieces hG S h2)
    by_cases c : x < x'
    · rw [ite_eq_left c]
      by_cases d1 : x / S = i ∧ main L S P G x = A ∧ B ≠ i ∧ B ≠ A
      · by_cases d2 : x' / S = i ∧ main L S P G x' = A ∧ B ≠ i ∧ B ≠ A
        · rw [ite_eq_left d1, ite_eq_left d2, ite_eq_left ⟨c, d1.1, d2.1⟩]
          exact Nat.mul_le_mul_right _ (key' x d1.1 d1.2.1)
        · rw [ite_eq_right d2, Nat.mul_zero]; exact Nat.zero_le _
      · rw [ite_eq_right d1, Nat.zero_mul]; exact Nat.zero_le _
    · rw [ite_eq_right c]; exact Nat.zero_le _
  · refine Nat.le_trans (N2_le fun x x' _ _ => ?_) (cross_pieces hG S h2)
    by_cases c : x < x'
    · rw [ite_eq_left c]
      by_cases d1 : x / S = i ∧ main L S P G x = A ∧ B ≠ i ∧ B ≠ A
      · by_cases d2 : x' / S = i ∧ main L S P G x' = A ∧ B ≠ i ∧ B ≠ A
        · rw [ite_eq_left d1, ite_eq_left d2, ite_eq_left ⟨c, d1.1, d2.1⟩]
          exact Nat.mul_le_mul_left _ (key' x' d2.1 d2.2.1)
        · rw [ite_eq_right d2, Nat.mul_zero]; exact Nat.zero_le _
      · rw [ite_eq_right d1, Nat.zero_mul]; exact Nat.zero_le _
    · rw [ite_eq_right c]; exact Nat.zero_le _
/-- There are only few edges to the wrong pieces. -/
theorem minor_bound (hL : L = P * S) (hP : 0 < P) (hS : 0 < S) (h : Nat) : h * N2 L (minor L S P G) ≤ P * (P * (P * (h * (2 * S) + h * h + 4 * X G L))) := by
  rw [minor_groups hL hP, ← sumN_mul]
  refine Nat.le_trans (sumN_le fun i _ => ?_) (Nat.le_of_eq (sumN_const P _))
  rw [← sumN_mul]
  refine Nat.le_trans (sumN_le fun A _ => ?_) (Nat.le_of_eq (sumN_const P _))
  rw [← sumN_mul]
  exact Nat.le_trans (sumN_le fun B hB => group_bound hG hS hB h) (Nat.le_of_eq (sumN_const P _))
end
end BookCrossing.Beyond
