import BookCrossing.Beyond.Base
/-! The number of pairs of close vertices whose edges go to different pieces. -/
namespace BookCrossing.Beyond
open BookCrossing.Every BookCrossing.Order

/-- `1` for two different positions with distance at most `s` -/
def near (s x x' : Nat) : Nat := if x ≠ x' ∧ x' ≤ x + s ∧ x ≤ x' + s then 1 else 0
theorem near_symm (s x x' : Nat) : near s x x' = near s x' x := by
  unfold near
  by_cases h : x ≠ x' ∧ x' ≤ x + s ∧ x ≤ x' + s
  · rw [ite_eq_left h, ite_eq_left ⟨Ne.symm h.1, h.2.2, h.2.1⟩]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨Ne.symm h'.1, h'.2.2, h'.2.1⟩]
theorem near_count (n s x : Nat) : sumN n (near s x) ≤ 2 * s := by
  have h1 := count_interval n (x + 1) s
  have h2 := count_interval n (x - s) s
  refine Nat.le_trans ?_ (Nat.le_trans (Nat.add_le_add h1 h2) (by omega))
  rw [← sumN_add]
  refine sumN_le fun x' _ => ?_
  unfold near
  by_cases h : x ≠ x' ∧ x' ≤ x + s ∧ x ≤ x' + s
  · rw [ite_eq_left h]
    rcases Nat.lt_or_gt_of_ne h.1 with h3 | h3
    · rw [ite_eq_left (c := x + 1 ≤ x' ∧ x' < x + 1 + s) (by omega)]; exact Nat.le_add_right _ _
    · rw [ite_eq_left (c := x - s ≤ x' ∧ x' < x - s + s) (by omega)]; exact Nat.le_add_left _ _
  · rw [ite_eq_right h]; exact Nat.zero_le _

section
variable {f g : Nat → Nat} (hf : ∀ x, f x ≤ 1) (hg : ∀ x, g x ≤ 1) (n s W : Nat)
include hf hg
omit hf in
theorem after_shift (x x' : Nat) (h : x ≤ x' + s) : after n g x' ≤ after n g x + s := by
  have h1 := count_interval n (x' + 1) s
  refine Nat.le_trans ?_ (Nat.add_le_add_left h1 _)
  unfold after
  rw [← sumN_add]
  refine sumN_le fun z _ => ?_
  have := hg z
  by_cases c : x' < z
  · by_cases c' : x < z
    · rw [ite_eq_left c, ite_eq_left c']; omega
    · rw [ite_eq_left c, ite_eq_right c', ite_eq_left (by omega)]; omega
  · rw [ite_eq_right c]; exact Nat.zero_le _
/-- If there are only few pairs `x < x'` with `f x = g x' = 1`, then there are only few close pairs at all. -/
theorem few_close : W * (N2 n fun x x' => near s x x' * (f x * g x')) ≤ 2 * s * (t2 n (fun a b => f a * g b) + W * (W + s)) := by
  have key : ∀ x, W * (sumN n fun x' => near s x x' * (f x * g x')) ≤ 2 * s * (sumN n fun x' => if x < x' then f x * g x' else 0) + W * sumN n fun x' => near s x x' * (g x' * if after n g x' < W + s then 1 else 0) := by
    intro x
    have h1 := near_count n s x
    rcases bit_cases (hf x) with h | h
    · rw [sumN_congr (G := fun _ => 0) fun x' _ => by rw [h, Nat.zero_mul, Nat.mul_zero], sumN_zero, Nat.mul_zero]; exact Nat.zero_le _
    · have e1 : (sumN n fun x' => if x < x' then f x * g x' else 0) = after n g x := sumN_congr fun x' _ => by rw [h, Nat.one_mul]
      rw [e1]
      rcases Nat.lt_or_ge (after n g x) W with h2 | h2
      · refine Nat.le_trans (Nat.mul_le_mul_left W (sumN_le fun x' _ => ?_)) (Nat.le_add_left _ _)
        rw [h, Nat.one_mul]
        unfold near
        by_cases c : x ≠ x' ∧ x' ≤ x + s ∧ x ≤ x' + s
        · have := after_shift hg n s x x' c.2.2
          rw [ite_eq_left c, ite_eq_left (by omega), Nat.mul_one]; exact Nat.le_refl _
        · rw [ite_eq_right c, Nat.zero_mul]; exact Nat.zero_le _
      · have h3 : (sumN n fun x' => near s x x' * (f x * g x')) ≤ 2 * s := Nat.le_trans (sumN_le fun x' _ => by
          rw [h, Nat.one_mul]; exact Nat.le_trans (Nat.mul_le_mul_left _ (hg x')) (Nat.le_of_eq (Nat.mul_one _))) h1
        have h4 := Nat.mul_le_mul h2 h3
        rw [Nat.mul_comm (after n g x)] at h4
        omega
  have h1 : (N2 n fun x x' => near s x x' * (g x' * if after n g x' < W + s then 1 else 0)) ≤ 2 * s * (W + s) := by
    rw [N2_comm]
    refine Nat.le_trans (sumN_le fun x' _ => ?_) (Nat.le_trans (Nat.le_of_eq (sumN_mul n (2 * s) fun x' => g x' * if after n g x' < W + s then 1 else 0)) (Nat.mul_le_mul_left _ (count_last hg n (W + s))))
    rw [sumN_mul_right]
    refine Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_eq (sumN_congr fun x _ => near_symm s x x')) (near_count n s x'))
  have h2 := sumN_le (n := n) fun x _ => key x
  rw [sumN_mul, sumN_add, sumN_mul, sumN_mul] at h2
  have h3 := Nat.mul_le_mul_left W h1
  rw [t2_eq, Nat.mul_add, show 2 * s * (W * (W + s)) = W * (2 * s * (W + s)) by grind]
  exact Nat.le_trans h2 (Nat.add_le_add_left h3 _)
end

section
variable {L S : Nat} {J : Nat → Nat} {G : Nat → Nat → Nat} (hG : Clean L S J G)
include hG
theorem deg_main (x : Nat) : deg L S G x (J x) = degree L G x := by
  refine sumN_congr fun y _ => ?_
  by_cases c : y / S = J x
  · rw [ite_eq_left c]
  · rw [ite_eq_right c]
    rcases bit_cases (hG.le x y) with h | h
    · exact h.symm
    · exact absurd (hG.piece x y h).1 c
theorem degree_zero {x : Nat} (h : J x = x / S) : degree L G x = 0 := by
  refine (sumN_congr fun y _ => ?_).trans (sumN_zero L)
  rcases bit_cases (hG.le x y) with h1 | h1
  · exact h1
  · have := hG.piece x y h1; omega
omit hG in
/-- `1` for a vertex in the piece `i` with at least `ρ / 2` edges to the piece `A` -/
def sel (L S : Nat) (J : Nat → Nat) (G : Nat → Nat → Nat) (ρ i A x : Nat) : Nat := if x / S = i ∧ J x = A ∧ ρ ≤ 2 * degree L G x then 1 else 0
omit hG in
theorem sel_le (ρ i A x : Nat) : sel L S J G ρ i A x ≤ 1 := by unfold sel; split <;> omega
theorem sel_pairs (ρ : Nat) {i A B : Nat} (h : (i < A ∧ A < B) ∨ (A < B ∧ B < i) ∨ (B < i ∧ i < A)) :
    ρ * ρ * t2 L (fun a b => sel L S J G ρ i A a * sel L S J G ρ i B b) ≤ 4 * X G L := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left 4 (cross_pieces hG.toPage S h))
  rw [t2_eq, ← N2_mul, ← N2_mul]
  refine N2_le fun a b _ _ => ?_
  by_cases c : a < b
  · rw [ite_eq_left c]
    unfold sel
    by_cases c1 : a / S = i ∧ J a = A ∧ ρ ≤ 2 * degree L G a
    · by_cases c2 : b / S = i ∧ J b = B ∧ ρ ≤ 2 * degree L G b
      · rw [ite_eq_left c1, ite_eq_left c2, ite_eq_left ⟨c, c1.1, c2.1⟩, ← c1.2.1, ← c2.2.1, deg_main hG, deg_main hG]
        have h1 := Nat.mul_le_mul c1.2.2 c2.2.2
        have h2 : 2 * degree L G a * (2 * degree L G b) = 4 * (degree L G a * degree L G b) := by grind
        omega
      · rw [ite_eq_right c2, Nat.mul_zero, Nat.mul_zero]; exact Nat.zero_le _
    · rw [ite_eq_right c1, Nat.zero_mul, Nat.mul_zero]; exact Nat.zero_le _
  · rw [ite_eq_right c, Nat.mul_zero]; exact Nat.zero_le _
omit hG in
/-- `1` for two close vertices of the same piece whose edges go to different pieces -/
def switch (L S ρ s : Nat) (J : Nat → Nat) (G : Nat → Nat → Nat) (x x' : Nat) : Nat :=
  if x < x' ∧ x' ≤ x + s ∧ x / S = x' / S ∧ J x ≠ J x' ∧ ρ ≤ 2 * degree L G x ∧ ρ ≤ 2 * degree L G x' then 1 else 0
theorem switch_group {ρ : Nat} (hρ : 0 < ρ) (s W i A B : Nat) :
    W * (ρ * ρ) * (N2 L fun x x' => if A ≠ B ∧ x < x' ∧ x' ≤ x + s then sel L S J G ρ i A x * sel L S J G ρ i B x' else 0) ≤ 2 * s * (4 * X G L + ρ * ρ * (W * (W + s))) := by
  have zero : (∀ x x', (if A ≠ B ∧ x < x' ∧ x' ≤ x + s then sel L S J G ρ i A x * sel L S J G ρ i B x' else 0) = 0) →
      W * (ρ * ρ) * (N2 L fun x x' => if A ≠ B ∧ x < x' ∧ x' ≤ x + s then sel L S J G ρ i A x * sel L S J G ρ i B x' else 0) ≤ 2 * s * (4 * X G L + ρ * ρ * (W * (W + s))) := fun h => by
    rw [N2_congr (G := fun _ _ => 0) fun x x' _ _ => h x x', show (N2 L fun _ _ => 0) = 0 from (sumN_congr fun _ _ => sumN_zero L).trans (sumN_zero L), Nat.mul_zero]
    exact Nat.zero_le _
  have own : ∀ x, sel L S J G ρ i i x = 0 := fun x => ite_eq_right fun h => by
    have := degree_zero hG (h.2.1.trans h.1.symm); omega
  by_cases c0 : A = B
  · exact zero fun x x' => ite_eq_right fun h => h.1 c0
  by_cases c1 : A = i
  · subst c1; exact zero fun x x' => by rw [own, Nat.zero_mul]; split <;> rfl
  by_cases c2 : B = i
  · subst c2; exact zero fun x x' => by rw [own, Nat.mul_zero]; split <;> rfl
  -- the pairs with the wrong order cross
  have key : ∀ A' B', ((i < A' ∧ A' < B') ∨ (A' < B' ∧ B' < i) ∨ (B' < i ∧ i < A')) →
      W * (ρ * ρ) * (N2 L fun x x' => near s x x' * (sel L S J G ρ i A' x * sel L S J G ρ i B' x')) ≤ 2 * s * (4 * X G L + ρ * ρ * (W * (W + s))) := by
    intro A' B' h
    have h1 := few_close (sel_le (L := L) (S := S) (J := J) (G := G) ρ i A') (sel_le (L := L) (S := S) (J := J) (G := G) ρ i B') L s W
    have h2 := sel_pairs hG ρ h
    have h3 := Nat.mul_le_mul_left (ρ * ρ) h1
    have h4 := Nat.mul_le_mul_left (2 * s) h2
    rw [Nat.mul_add] at h3 ⊢
    grind
  rcases (by omega : ((i < A ∧ A < B) ∨ (A < B ∧ B < i) ∨ (B < i ∧ i < A)) ∨ ((i < B ∧ B < A) ∨ (B < A ∧ A < i) ∨ (A < i ∧ i < B))) with h | h
  · refine Nat.le_trans (Nat.mul_le_mul_left _ (N2_le fun x x' _ _ => ?_)) (key A B h)
    unfold near
    by_cases c : A ≠ B ∧ x < x' ∧ x' ≤ x + s
    · rw [ite_eq_left c, ite_eq_left (by omega), Nat.one_mul]; exact Nat.le_refl _
    · rw [ite_eq_right c]; exact Nat.zero_le _
  · refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) (key B A h)
    rw [N2_comm L fun x x' => near s x x' * _]
    refine N2_le fun x x' _ _ => ?_
    unfold near
    by_cases c : A ≠ B ∧ x < x' ∧ x' ≤ x + s
    · rw [ite_eq_left c, ite_eq_left (by omega), Nat.one_mul, Nat.mul_comm]; exact Nat.le_refl _
    · rw [ite_eq_right c]; exact Nat.zero_le _
/-- The edges of close vertices mostly go to the same piece. -/
theorem switch_bound {P ρ : Nat} (hL : L = P * S) (hJ : ∀ x, J x < P) (hρ : 0 < ρ) (s W : Nat) :
    W * (ρ * ρ) * N2 L (switch L S ρ s J G) ≤ P * (P * (P * (2 * s * (4 * X G L + ρ * ρ * (W * (W + s)))))) := by
  have e : N2 L (switch L S ρ s J G) ≤ sumN P fun i => sumN P fun A => sumN P fun B => N2 L fun x x' => if A ≠ B ∧ x < x' ∧ x' ≤ x + s then sel L S J G ρ i A x * sel L S J G ρ i B x' else 0 := by
    have e1 : (sumN P fun i => sumN P fun A => sumN P fun B => N2 L fun x x' => if A ≠ B ∧ x < x' ∧ x' ≤ x + s then sel L S J G ρ i A x * sel L S J G ρ i B x' else 0) =
        N2 L fun x x' => sumN P fun i => sumN P fun A => sumN P fun B => if A ≠ B ∧ x < x' ∧ x' ≤ x + s then sel L S J G ρ i A x * sel L S J G ρ i B x' else 0 := by
      have sw : ∀ F : Nat → Nat → Nat → Nat, (sumN P fun i => N2 L fun x x' => F i x x') = N2 L fun x x' => sumN P fun i => F i x x' := fun F => by
        unfold N2
        rw [sumN_comm]
        exact sumN_congr fun x _ => sumN_comm _ _ _
      rw [← sw]
      refine sumN_congr fun i _ => ?_
      rw [← sw]
      refine sumN_congr fun A _ => ?_
      rw [← sw]
    rw [e1]
    refine N2_le fun x x' hx _ => ?_
    unfold switch
    by_cases c : x < x' ∧ x' ≤ x + s ∧ x / S = x' / S ∧ J x ≠ J x' ∧ ρ ≤ 2 * degree L G x ∧ ρ ≤ 2 * degree L G x'
    · rw [ite_eq_left c]
      have h1 : x / S < P := by subst hL; rw [Nat.mul_comm] at hx; exact Nat.div_lt_of_lt_mul hx
      refine Nat.le_trans ?_ (term_le (fun i => sumN P fun A => sumN P fun B => if A ≠ B ∧ x < x' ∧ x' ≤ x + s then sel L S J G ρ i A x * sel L S J G ρ i B x' else 0) h1)
      refine Nat.le_trans ?_ (term_le (fun A => sumN P fun B => if A ≠ B ∧ x < x' ∧ x' ≤ x + s then sel L S J G ρ (x / S) A x * sel L S J G ρ (x / S) B x' else 0) (hJ x))
      refine Nat.le_trans ?_ (term_le (fun B => if J x ≠ B ∧ x < x' ∧ x' ≤ x + s then sel L S J G ρ (x / S) (J x) x * sel L S J G ρ (x / S) B x' else 0) (hJ x'))
      show 1 ≤ if J x ≠ J x' ∧ x < x' ∧ x' ≤ x + s then sel L S J G ρ (x / S) (J x) x * sel L S J G ρ (x / S) (J x') x' else 0
      unfold sel
      rw [ite_eq_left ⟨c.2.2.2.1, c.1, c.2.1⟩, ite_eq_left ⟨rfl, rfl, c.2.2.2.2.1⟩, ite_eq_left ⟨c.2.2.1.symm, rfl, c.2.2.2.2.2⟩]
      exact Nat.le_refl _
    · rw [ite_eq_right c]; exact Nat.zero_le _
  refine Nat.le_trans (Nat.mul_le_mul_left _ e) ?_
  rw [← sumN_mul]
  refine Nat.le_trans (sumN_le fun i _ => ?_) (Nat.le_of_eq (sumN_const P _))
  rw [← sumN_mul]
  refine Nat.le_trans (sumN_le fun A _ => ?_) (Nat.le_of_eq (sumN_const P _))
  rw [← sumN_mul]
  exact Nat.le_trans (sumN_le fun B _ => switch_group hG hρ s W i A B) (Nat.le_of_eq (sumN_const P _))
end
end BookCrossing.Beyond
