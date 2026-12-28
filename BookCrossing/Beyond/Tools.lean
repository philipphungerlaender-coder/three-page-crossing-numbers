import BookCrossing.Every.Main
/-! Tools for sums over all pairs of positions, and the ranks of the entries of a sequence of zeros and ones. -/
namespace BookCrossing.Beyond
open BookCrossing.Every BookCrossing.Order

/-! ## Sums over all pairs `x, y < L` -/
def N2 (L : Nat) (F : Nat → Nat → Nat) : Nat := sumN L fun x => sumN L fun y => F x y
section
variable {L : Nat} {F G : Nat → Nat → Nat}
theorem N2_congr (h : ∀ x y, x < L → y < L → F x y = G x y) : N2 L F = N2 L G := sumN_congr fun x hx => sumN_congr fun y hy => h x y hx hy
theorem N2_le (h : ∀ x y, x < L → y < L → F x y ≤ G x y) : N2 L F ≤ N2 L G := sumN_le fun x hx => sumN_le fun y hy => h x y hx hy
theorem N2_add (L : Nat) (F G : Nat → Nat → Nat) : N2 L (fun x y => F x y + G x y) = N2 L F + N2 L G := by unfold N2; simp only [sumN_add]
theorem N2_mul (L c : Nat) (F : Nat → Nat → Nat) : N2 L (fun x y => c * F x y) = c * N2 L F := by unfold N2; simp only [sumN_mul]
theorem N2_comm (L : Nat) (F : Nat → Nat → Nat) : N2 L F = N2 L fun x y => F y x := sumN_comm L L F
end
theorem sumN_mono_len (F : Nat → Nat) {a b : Nat} (h : a ≤ b) : sumN a F ≤ sumN b F := by
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
  rw [sumN_split]; exact Nat.le_add_right _ _
/-- one term of a sum -/
theorem term_le (F : Nat → Nat) {i n : Nat} (h : i < n) : F i ≤ sumN n F := by
  have h1 := sumN_mono_len F (show i + 1 ≤ n from h)
  exact Nat.le_trans (Nat.le_add_left _ _) h1
/-- the number of positions in an interval of length `l` -/
theorem count_interval (n a l : Nat) : sumN n (fun x => if a ≤ x ∧ x < a + l then 1 else 0) ≤ l := by
  have h : ∀ n, sumN n (fun x => if a ≤ x ∧ x < a + l then 1 else 0) ≤ min (n - a) l := fun n => by
    induction n with
    | zero => simp [sumN]
    | succ n ih => simp only [sumN]; split <;> omega
  exact Nat.le_trans (h n) (Nat.min_le_right _ _)

/-! ## Ranks -/
/-- The numbers of earlier ones are `0, 1, 2, …` for the ones of a sequence. -/
theorem rank_sum {s : Nat → Nat} (hs : ∀ y, s y ≤ 1) (f : Nat → Nat) : ∀ n, sumN n (fun y => s y * f (sumN y s)) = sumN (sumN n s) f
  | 0 => rfl
  | n + 1 => by
    simp only [sumN]
    rw [rank_sum hs f n]
    rcases bit_cases (hs n) with h | h
    · rw [h, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
    · rw [h, Nat.one_mul]; rfl
/-- the number of later ones -/
def after (n : Nat) (s : Nat → Nat) (x : Nat) : Nat := sumN n fun x' => if x < x' then s x' else 0
theorem after_succ (n : Nat) (s : Nat → Nat) (x : Nat) : after (n + 1) s (x + 1) = after n (fun i => s (i + 1)) x := by
  unfold after
  rw [sumN_first, ite_eq_right (by omega), Nat.zero_add]
  exact sumN_congr fun i _ => by
    by_cases h : x < i
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
theorem after_zero (n : Nat) (s : Nat → Nat) : after (n + 1) s 0 = sumN n fun i => s (i + 1) := by
  unfold after
  rw [sumN_first, ite_eq_right (by omega), Nat.zero_add]
  exact sumN_congr fun i _ => ite_eq_left (by omega)
/-- The numbers of later ones are `0, 1, 2, …` in some order. -/
theorem rank_sum' (f : Nat → Nat) : ∀ (n : Nat) (s : Nat → Nat), (∀ y, s y ≤ 1) → sumN n (fun x => s x * f (after n s x)) = sumN (sumN n s) f
  | 0, _, _ => rfl
  | n + 1, s, hs => by
    have ih := rank_sum' f n (fun i => s (i + 1)) fun y => hs _
    have e : (sumN n fun i => s (i + 1) * f (after (n + 1) s (i + 1))) = sumN n fun i => s (i + 1) * f (after n (fun i => s (i + 1)) i) := sumN_congr fun i _ => by rw [after_succ]
    rw [sumN_first, sumN_first s, after_zero, e, ih]
    rcases bit_cases (hs 0) with h | h
    · rw [h, Nat.zero_mul, Nat.zero_add, Nat.zero_add]
    · rw [h, Nat.one_mul, Nat.add_comm 1]
      show _ = sumN _ f + f _
      omega
/-- For at most `M` ones there are fewer than `M` later ones. -/
theorem count_last {s : Nat → Nat} (hs : ∀ y, s y ≤ 1) (n M : Nat) : sumN n (fun x => s x * if after n s x < M then 1 else 0) ≤ M := by
  rw [rank_sum' (fun r => if r < M then 1 else 0) n s hs, count_lt]
  exact Nat.min_le_right _ _
/-- a position with the largest value -/
def argmax (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if f (argmax f n) < f n then n else argmax f n
theorem le_argmax (f : Nat → Nat) : ∀ n i, i < n → f i ≤ f (argmax f n)
  | n + 1, i, h => by
    unfold argmax
    rcases Nat.lt_or_ge i n with h1 | h1
    · have := le_argmax f n i h1
      split <;> omega
    · have e : i = n := by omega
      subst e
      split <;> omega
theorem argmax_lt (f : Nat → Nat) : ∀ n, 0 < n → argmax f n < n
  | 1, _ => by unfold argmax; split <;> simp [argmax]
  | n + 2, _ => by
    have := argmax_lt f (n + 1) (by omega)
    rw [argmax]
    split <;> omega
end BookCrossing.Beyond
