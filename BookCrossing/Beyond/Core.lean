import BookCrossing.Beyond.Gains
/-! The edges between two pieces: if all vertices have about `ρ` edges, then the kinds of the vertices behind one end of an edge fit to the kinds of the vertices before the other end. -/
namespace BookCrossing.Beyond
open BookCrossing.Every BookCrossing.Order

/-- the distance of two numbers -/
def ad (a b : Nat) : Nat := (a - b) + (b - a)
theorem count_eq (n a l : Nat) (h : a + l ≤ n) : sumN n (fun x => if a ≤ x ∧ x < a + l then 1 else 0) = l := by
  have h1 : ∀ n, sumN n (fun x => if a ≤ x ∧ x < a + l then 1 else 0) = min (n - a) l := fun n => by
    induction n with
    | zero => simp [sumN]
    | succ n ih => simp only [sumN]; split <;> omega
  rw [h1]; omega
theorem next_right_eq {L s x : Nat} (h : x + s < L) : sumN L (next s x) = s := by
  refine (sumN_congr fun x' _ => ?_).trans (count_eq L (x + 1) s (by omega))
  unfold next
  by_cases c : x < x' ∧ x' ≤ x + s
  · rw [ite_eq_left c, ite_eq_left (by omega)]
  · rw [ite_eq_right c, ite_eq_right (by omega)]
theorem next_left_eq {L s y : Nat} (h : s ≤ y) (hy : y < L) : (sumN L fun y' => next s y' y) = s := by
  refine (sumN_congr fun y' _ => ?_).trans (count_eq L (y - s) s (by omega))
  unfold next
  by_cases c : y' < y ∧ y ≤ y' + s
  · rw [ite_eq_left c, ite_eq_left (by omega)]
  · rw [ite_eq_right c, ite_eq_right (by omega)]
theorem next_le (s x x' : Nat) : next s x x' ≤ 1 := by unfold next; split <;> omega
theorem next_mono {s s' : Nat} (h : s' ≤ s) (x x' : Nat) : next s' x x' ≤ next s x x' := by
  unfold next
  by_cases c : x < x' ∧ x' ≤ x + s'
  · rw [ite_eq_left c, ite_eq_left (by omega)]; exact Nat.le_refl _
  · rw [ite_eq_right c]; exact Nat.zero_le _

/-! ## Bounds for sums of integers -/
theorem S_bd {F : Nat → Int} {H : Nat → Nat} : ∀ {n : Nat}, (∀ i, i < n → -(H i : Int) ≤ F i ∧ F i ≤ H i) → -((sumN n H : Nat) : Int) ≤ S n F ∧ S n F ≤ (sumN n H : Nat)
  | 0, _ => ⟨Int.le_refl _, Int.le_refl _⟩
  | n + 1, h => by
    have h1 := S_bd (n := n) fun i hi => h i (by omega)
    have h2 := h n (by omega)
    rw [S_succ]
    show -((sumN n H + H n : Nat) : Int) ≤ _ ∧ _ ≤ ((sumN n H + H n : Nat) : Int)
    omega
def S2 (L : Nat) (F : Nat → Nat → Int) : Int := S L fun x => S L fun y => F x y
theorem S2_bd {F : Nat → Nat → Int} {H : Nat → Nat → Nat} {L : Nat} (h : ∀ x y, -(H x y : Int) ≤ F x y ∧ F x y ≤ H x y) : -((N2 L H : Nat) : Int) ≤ S2 L F ∧ S2 L F ≤ (N2 L H : Nat) :=
  S_bd fun x _ => S_bd fun y _ => h x y
theorem S2_add (L : Nat) (F G : Nat → Nat → Int) : S2 L (fun x y => F x y + G x y) = S2 L F + S2 L G := by unfold S2; simp only [S_add]
theorem S2_sub (L : Nat) (F G : Nat → Nat → Int) : S2 L (fun x y => F x y - G x y) = S2 L F - S2 L G := by unfold S2; simp only [S_sub]
theorem S2_rows (L : Nat) (F G : Nat → Nat → Int) (c : Nat → Int) (h : ∀ x y, F x y = c x * G x y) : S2 L F = S L fun x => c x * S L (G x) := S_ext (fun x => by rw [S_ext (h x), S_mul]) L

section
variable (L : Nat) (R : Nat → Nat → Nat)
/-- the edges `x' y'` of `R` with `x < x'`, `y ≤ y'` or `x' ≤ x`, `y' < y` -/
def kap (x y : Nat) : Nat := N2 L fun x' y' => if (x < x' ∧ y ≤ y') ∨ (x' ≤ x ∧ y' < y) then R x' y' else 0
def col (y : Nat) : Nat := sumN L fun x => R x y
end

section
variable {L : Nat} {R : Nat → Nat → Nat} {e : Nat → Int} (he : ∀ x, e x = 1 ∨ e x = -1) (hR : ∀ x y, R x y ≠ 0 → e x + e y = 0)
include he hR
theorem quad_sign (x y : Nat) : -((kap L R x y : Nat) : Int) ≤ S2 L (fun x' y' => if x < x' then R x' y' * e x' else 0) + S2 L (fun x' y' => if y' < y then R x' y' * e y' else 0) ∧
    S2 L (fun x' y' => if x < x' then R x' y' * e x' else 0) + S2 L (fun x' y' => if y' < y then R x' y' * e y' else 0) ≤ (kap L R x y : Nat) := by
  rw [← S2_add]
  refine S2_bd fun x' y' => ?_
  by_cases h : R x' y' = 0
  · rw [h]; simp
  · have h1 := hR x' y' h
    have h2 := he x'
    by_cases c1 : x < x' <;> by_cases c2 : y' < y
    · rw [ite_eq_left c1, ite_eq_left c2, ite_eq_right (by omega), ← Int.mul_add, h1]; simp
    · rw [ite_eq_left c1, ite_eq_right c2, ite_eq_left (by omega)]
      rcases h2 with h2 | h2 <;> rw [h2] <;> omega
    · rw [ite_eq_right c1, ite_eq_left c2, ite_eq_left (by omega)]
      rcases h2 with h2 | h2 <;> rw [show e y' = - e x' by omega, h2] <;> omega
    · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right (by omega)]; simp
omit he hR in
theorem quad_count (x y : Nat) : -((kap L R x y : Nat) : Int) ≤ S2 L (fun x' y' => if x < x' then R x' y' else 0) - S2 L (fun x' y' => if y' < y then R x' y' else 0) ∧
    S2 L (fun x' y' => if x < x' then R x' y' else 0) - S2 L (fun x' y' => if y' < y then R x' y' else 0) ≤ (kap L R x y : Nat) := by
  rw [← S2_sub]
  refine S2_bd fun x' y' => ?_
  by_cases c1 : x < x' <;> by_cases c2 : y' < y
  · rw [ite_eq_left c1, ite_eq_left c2, ite_eq_right (by omega)]; omega
  · rw [ite_eq_left c1, ite_eq_right c2, ite_eq_left (by omega)]; omega
  · rw [ite_eq_right c1, ite_eq_left c2, ite_eq_left (by omega)]; omega
  · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right (by omega)]; omega
omit hR in
/-- between two rows the sum of the signs is at most the number of edges -/
theorem strip (y₁ y₂ : Nat) (E : Int) (h1 : S2 L (fun x' y' => if y' < y₁ then R x' y' else 0) - S2 L (fun x' y' => if y' < y₂ then R x' y' else 0) ≤ E)
    (h2 : -E ≤ S2 L (fun x' y' => if y' < y₁ then R x' y' else 0) - S2 L (fun x' y' => if y' < y₂ then R x' y' else 0)) :
    -E ≤ S2 L (fun x' y' => if y' < y₁ then R x' y' * e y' else 0) - S2 L (fun x' y' => if y' < y₂ then R x' y' * e y' else 0) ∧
    S2 L (fun x' y' => if y' < y₁ then R x' y' * e y' else 0) - S2 L (fun x' y' => if y' < y₂ then R x' y' * e y' else 0) ≤ E := by
  have key : ∀ a b, a ≤ b → S2 L (fun x' y' => if y' < b then R x' y' * e y' else 0) - S2 L (fun x' y' => if y' < a then R x' y' * e y' else 0) ≤ S2 L (fun x' y' => if y' < b then R x' y' else 0) - S2 L (fun x' y' => if y' < a then R x' y' else 0) ∧
      -(S2 L (fun x' y' => if y' < b then (R x' y' : Int) else 0) - S2 L (fun x' y' => if y' < a then R x' y' else 0)) ≤ S2 L (fun x' y' => if y' < b then R x' y' * e y' else 0) - S2 L (fun x' y' => if y' < a then R x' y' * e y' else 0) := by
    intro a b hab
    have a1 : ∀ x' y', (if y' < b then (R x' y' : Int) * e y' else 0) - (if y' < a then R x' y' * e y' else 0) ≤ (if y' < b then (R x' y' : Int) else 0) - (if y' < a then (R x' y' : Int) else 0) ∧
        0 ≤ ((if y' < b then (R x' y' : Int) else 0) - (if y' < a then (R x' y' : Int) else 0)) + ((if y' < b then (R x' y' : Int) * e y' else 0) - (if y' < a then R x' y' * e y' else 0)) := by
      intro x' y'
      by_cases c1 : y' < b <;> by_cases c2 : y' < a
      · rw [ite_eq_left c1, ite_eq_left c2, ite_eq_left c1, ite_eq_left c2]; omega
      · rw [ite_eq_left c1, ite_eq_right c2, ite_eq_left c1, ite_eq_right c2]
        rcases he y' with h | h <;> rw [h] <;> omega
      · omega
      · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c1, ite_eq_right c2]; omega
    have a2 : S2 L (fun x' y' => (if y' < b then (R x' y' : Int) * e y' else 0) - (if y' < a then R x' y' * e y' else 0)) ≤ S2 L fun x' y' => (if y' < b then (R x' y' : Int) else 0) - (if y' < a then (R x' y' : Int) else 0) :=
      S_mono fun x' _ => S_mono fun y' _ => (a1 x' y').1
    have a3 : 0 ≤ S2 L fun x' y' => ((if y' < b then (R x' y' : Int) else 0) - (if y' < a then (R x' y' : Int) else 0)) + ((if y' < b then (R x' y' : Int) * e y' else 0) - (if y' < a then R x' y' * e y' else 0)) :=
      S_nonneg fun x' _ => S_nonneg fun y' _ => (a1 x' y').2
    rw [S2_add] at a3
    simp only [S2_sub] at a2 a3
    omega
  rcases Nat.le_total y₁ y₂ with h | h
  · have := key y₁ y₂ h; omega
  · have := key y₂ y₁ h; omega
end
end BookCrossing.Beyond
