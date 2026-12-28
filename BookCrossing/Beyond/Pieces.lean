import BookCrossing.Beyond.Tools
/-! We divide the positions into pieces of `S` consecutive positions, so `x / S` is the piece of `x`. Crossings between edges that connect the same two pieces, and between edges that start in the same piece. -/
namespace BookCrossing.Beyond
open BookCrossing.Every BookCrossing.Order

/-- the edges on one page between the positions `0, …, L - 1` -/
structure Page (L : Nat) (G : Nat → Nat → Nat) : Prop where
  le : ∀ x y, G x y ≤ 1
  symm : ∀ x y, G x y = G y x
  rng : ∀ x y, G x y = 1 → x < L ∧ y < L

/-- number of edges from `x` to the piece `j` -/
def deg (L S : Nat) (G : Nat → Nat → Nat) (x j : Nat) : Nat := sumN L fun y => if y / S = j then G x y else 0
/-- number of edges at `x` -/
def degree (L : Nat) (G : Nat → Nat → Nat) (x : Nat) : Nat := sumN L fun y => G x y

/-- the crossings in terms of all quadruples of positions -/
def cr4 (G : Nat → Nat → Nat) (a b c d : Nat) : Nat := if a < b ∧ b < c ∧ c < d then G a c * G b d else 0
theorem X_full (G : Nat → Nat → Nat) (L : Nat) : Q L (cr4 G) = X G L := full4 L fun a b c d => G a c * G b d
theorem Q_le {L : Nat} {F G : Nat → Nat → Nat → Nat → Nat} (h : ∀ x y z w, F x y z w ≤ G x y z w) : Q L F ≤ Q L G :=
  sumN_le fun x _ => sumN_le fun y _ => sumN_le fun z _ => sumN_le fun w _ => h x y z w
theorem Q_swap (L : Nat) (H : Nat → Nat → Nat → Nat → Nat) : (Q L fun x y z w => H z w x y) = Q L H := by
  rw [Q23, Q12, Q34, Q23]
theorem Q_turn (L : Nat) (H : Nat → Nat → Nat → Nat → Nat) : (Q L fun x y z w => H w x y z) = Q L H := by
  rw [Q34, Q23, Q12]
theorem Q_mul2 (L : Nat) (F G : Nat → Nat → Nat → Nat) : (N2 L fun x y => (sumN L fun z => F x y z) * sumN L fun w => G x y w) = Q L fun x y z w => F x y z * G x y w := by
  unfold N2 Q
  refine sumN_congr fun x _ => sumN_congr fun y _ => ?_
  show (sumN L fun z => F x y z) * (sumN L fun w => G x y w) = _
  rw [← sumN_mul_right]
  exact sumN_congr fun z _ => (sumN_mul _ _ _).symm

theorem piece_lt {S x y : Nat} (h : x / S < y / S) : x < y := by
  apply Nat.lt_of_not_le
  intro h1
  have := Nat.div_le_div_right (c := S) h1
  omega

section
variable {L : Nat} {G : Nat → Nat → Nat} (hG : Page L G) (S : Nat)
include hG
/-- Edges from one piece `i` to two other pieces `A` and `B`: they cross if the ends in the piece `i` have the wrong order. -/
theorem cross_pieces {i A B : Nat} (h : (i < A ∧ A < B) ∨ (A < B ∧ B < i) ∨ (B < i ∧ i < A)) :
    (N2 L fun x x' => if x < x' ∧ x / S = i ∧ x' / S = i then deg L S G x A * deg L S G x' B else 0) ≤ X G L := by
  have e : (N2 L fun x x' => if x < x' ∧ x / S = i ∧ x' / S = i then deg L S G x A * deg L S G x' B else 0) =
      Q L fun x x' y y' => (if x < x' ∧ x / S = i ∧ x' / S = i then if y / S = A then G x y else 0 else 0) * if y' / S = B then G x' y' else 0 := by
    rw [← Q_mul2 L (fun x x' y => if x < x' ∧ x / S = i ∧ x' / S = i then if y / S = A then G x y else 0 else 0) fun _ x' y' => if y' / S = B then G x' y' else 0]
    refine N2_congr fun x x' _ _ => ?_
    show _ = (sumN L fun y => if x < x' ∧ x / S = i ∧ x' / S = i then if y / S = A then G x y else 0 else 0) * _
    rw [sumN_ite]
    split
    · rfl
    · rw [Nat.zero_mul]
  rw [e, ← X_full]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Q_le fun x x' y y' => ?_
    by_cases c1 : x < x' ∧ x / S = i ∧ x' / S = i
    · by_cases c2 : y / S = A
      · by_cases c3 : y' / S = B
        · rw [ite_eq_left c1, ite_eq_left c2, ite_eq_left c3]
          unfold cr4
          rw [ite_eq_left ⟨c1.1, piece_lt (S := S) (by omega), piece_lt (S := S) (by omega)⟩]
          exact Nat.le_refl _
        · rw [ite_eq_right c3, Nat.mul_zero]; exact Nat.zero_le _
      · rw [ite_eq_left c1, ite_eq_right c2, Nat.zero_mul]; exact Nat.zero_le _
    · rw [ite_eq_right c1, Nat.zero_mul]; exact Nat.zero_le _
  · rw [← Q_swap L (cr4 G)]
    refine Q_le fun x x' y y' => ?_
    by_cases c1 : x < x' ∧ x / S = i ∧ x' / S = i
    · by_cases c2 : y / S = A
      · by_cases c3 : y' / S = B
        · rw [ite_eq_left c1, ite_eq_left c2, ite_eq_left c3]
          unfold cr4
          rw [ite_eq_left ⟨piece_lt (S := S) (by omega), piece_lt (S := S) (by omega), c1.1⟩, hG.symm x y, hG.symm x' y']
          exact Nat.le_refl _
        · rw [ite_eq_right c3, Nat.mul_zero]; exact Nat.zero_le _
      · rw [ite_eq_left c1, ite_eq_right c2, Nat.zero_mul]; exact Nat.zero_le _
    · rw [ite_eq_right c1, Nat.zero_mul]; exact Nat.zero_le _
  · rw [← Q_turn L (cr4 G)]
    refine Q_le fun x x' y y' => ?_
    by_cases c1 : x < x' ∧ x / S = i ∧ x' / S = i
    · by_cases c2 : y / S = A
      · by_cases c3 : y' / S = B
        · rw [ite_eq_left c1, ite_eq_left c2, ite_eq_left c3]
          unfold cr4
          rw [ite_eq_left ⟨piece_lt (S := S) (by omega), c1.1, piece_lt (S := S) (by omega)⟩, hG.symm x' y', Nat.mul_comm]
          exact Nat.le_refl _
        · rw [ite_eq_right c3, Nat.mul_zero]; exact Nat.zero_le _
      · rw [ite_eq_left c1, ite_eq_right c2, Nat.zero_mul]; exact Nat.zero_le _
    · rw [ite_eq_right c1, Nat.zero_mul]; exact Nat.zero_le _

omit hG in
/-- `1` if the edges `x y` and `x' y'` between the same two pieces cross, where `x < x'` -/
def par (S : Nat) (G : Nat → Nat → Nat) (x x' y y' : Nat) : Nat := if x < x' ∧ y < y' ∧ x / S = x' / S ∧ y / S = y' / S ∧ x / S ≠ y / S then G x y * G x' y' else 0
theorem parallel : Q L (par S G) ≤ 2 * X G L := by
  rw [Nat.two_mul]
  have e : X G L + X G L = Q L fun x x' y y' => cr4 G x x' y y' + cr4 G y y' x x' := by
    rw [Q_add L (cr4 G) fun x x' y y' => cr4 G y y' x x', Q_swap L (cr4 G), X_full]
  rw [e]
  refine Q_le fun x x' y y' => ?_
  unfold par
  by_cases c : x < x' ∧ y < y' ∧ x / S = x' / S ∧ y / S = y' / S ∧ x / S ≠ y / S
  · rw [ite_eq_left c]
    rcases Nat.lt_or_gt_of_ne c.2.2.2.2 with h | h
    · refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_add_right _ _)
      unfold cr4
      rw [ite_eq_left ⟨c.1, piece_lt (S := S) (by omega), c.2.1⟩]
    · refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_add_left _ _)
      unfold cr4
      rw [ite_eq_left ⟨c.2.1, piece_lt (S := S) (by omega), c.1⟩, hG.symm x y, hG.symm x' y']
  · rw [ite_eq_right c]; exact Nat.zero_le _
end
end BookCrossing.Beyond
