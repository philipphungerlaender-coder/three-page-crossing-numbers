import BookCrossing.Every.OnePage
/-! Closed forms and summation over the pages. -/
namespace BookCrossing.Every

theorem tri_sum (i : Nat) : ∀ m, 2 * sumN m (fun j => i - j) + (i - m) * (i - m + 1) = i * (i + 1)
  | 0 => by simp [sumN]
  | m + 1 => by
    have ih := tri_sum i m
    simp only [sumN]
    rcases Nat.lt_or_ge m i with h | h
    · obtain ⟨x, hx⟩ : ∃ x, i - m = x + 1 := ⟨i - m - 1, by omega⟩
      rw [show i - (m + 1) = x by omega, hx]
      rw [hx] at ih
      grind
    · rw [show i - (m + 1) = 0 by omega]
      rw [show i - m = 0 by omega] at ih ⊢
      omega
theorem tet_sum (i : Nat) : ∀ n, 3 * sumN n (fun m => (i - m) * (i - m + 1)) + (i - n) * (i - n + 1) * (i - n + 2) = i * (i + 1) * (i + 2)
  | 0 => by simp [sumN]
  | n + 1 => by
    have ih := tet_sum i n
    simp only [sumN]
    rcases Nat.lt_or_ge n i with h | h
    · obtain ⟨x, hx⟩ : ∃ x, i - n = x + 1 := ⟨i - n - 1, by omega⟩
      rw [show i - (n + 1) = x by omega, hx]
      rw [hx] at ih
      grind
    · rw [show i - (n + 1) = 0 by omega]
      rw [show i - n = 0 by omega] at ih ⊢
      omega
theorem SP_closed (n i : Nat) (hi : i ≤ n) : 6 * SP n i + i * (i + 1) * (i + 2) = 3 * (n * (i * (i + 1))) := by
  have h1 : 2 * SP n i + sumN n (fun m => (i - m) * (i - m + 1)) = n * (i * (i + 1)) := by
    unfold SP
    rw [t2_rows, ← sumN_mul, ← sumN_rev fun m => (i - m) * (i - m + 1), ← sumN_add, ← sumN_const]
    refine sumN_congr fun a _ => ?_
    rw [← tri_sum i (n - 1 - a)]
    congr 2
    exact sumN_congr fun j _ => by congr 1; omega
  have h2 := tet_sum i n
  rw [show i - n = 0 by omega] at h2
  omega
theorem SQ_closed (n i : Nat) (hi : i + 1 ≤ n) : 6 * SQ n i = i * (i + 1) * (i + 2) := by
  have h1 : 2 * SQ n i = sumN n fun m => (i - m) * (i - m + 1) := by
    unfold SQ
    rw [← full_rows, t2_rows, ← sumN_mul]
    refine sumN_congr fun a _ => ?_
    have h := tri_sum (i - a) (n - 1 - a)
    rw [show i - a - (n - 1 - a) = 0 by omega] at h
    rw [← h, Nat.zero_mul, Nat.add_zero]
    congr 1
    exact sumN_congr fun j _ => by omega
  have h2 := tet_sum i n
  rw [show i - n = 0 by omega] at h2
  omega
theorem sum_single (F : Nat → Nat) (x : Nat) : ∀ k, sumN k (fun p => if x = p then F p else 0) = if x < k then F x else 0
  | 0 => rfl
  | k + 1 => by
    simp only [sumN, sum_single F x k]
    by_cases h : x = k
    · subst h; simp
    · by_cases h1 : x < k
      · simp [h, h1, Nat.lt_succ_of_lt h1]
      · simp [h, h1, show ¬ x < k + 1 by omega]
/-- the edges on page `p`; `col a b` is the page of the edge between `a < b` -/
def pg (col : Nat → Nat → Nat) (p a b : Nat) : Nat := if col a b = p then 1 else 0
theorem pg_le (col : Nat → Nat → Nat) (p a b : Nat) : pg col p a b ≤ 1 := by unfold pg; split <;> omega

/-! ## Graphs: `col a b < k` is the page of the edge between `a < b`, and `col a b = k` means that there is no edge -/
/-- number of crossings -/
def TG (col : Nat → Nat → Nat) (k n : Nat) : Nat := t4 n fun a b c d => if col a c < k ∧ col a c = col b d then 1 else 0
section
variable (col : Nat → Nat → Nat) (k : Nat)
theorem TG_pages (n : Nat) : TG col k n = sumN k fun p => X (pg col p) n := by
  unfold TG X
  rw [← t4_sumN]
  refine t4_congr fun a b c d _ _ _ _ => ?_
  have h := sum_single (fun p => pg col p b d) (col a c) k
  have e : (sumN k fun p => pg col p a c * pg col p b d) = sumN k fun p => if col a c = p then pg col p b d else 0 := by
    refine sumN_congr fun p _ => ?_
    unfold pg
    by_cases h : col a c = p <;> simp [h]
  rw [e, h]
  unfold pg
  by_cases h1 : col a c < k
  · rw [ite_eq_left h1]
    by_cases h2 : col a c = col b d
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h2.symm]
    · rw [ite_eq_right fun h => h2 h.2, ite_eq_right fun h' => h2 h'.symm]
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.1]
theorem Y_pages_graph (n i : Nat) : (sumN k fun p => Y (pg col p) n i) = t2 n fun a b => if col a b < k then lev n i a b else 0 := by
  unfold Y
  rw [← t2_sumN]
  refine t2_congr fun a b _ _ => ?_
  have h := sum_single (fun _ => lev n i a b) (col a b) k
  refine Eq.trans (sumN_congr fun p _ => ?_) h
  unfold pg
  by_cases h : col a b = p <;> simp [h]
end

/-! ## Pairs of vertices with a given distance -/
theorem diag (F : Nat → Nat → Nat) (n e : Nat) (he : 1 ≤ e) : t2 n (fun u v => if v = u + e then F u v else 0) = sumN (n - e) fun u => F u (u + e) := by
  rw [t2_rows]
  have h : ∀ u, u < n → (sumN (n - 1 - u) fun j => if u + 1 + j = u + e then F u (u + 1 + j) else 0) = if u < n - e then F u (u + e) else 0 := by
    intro u hu
    have h1 := sum_single (fun j => F u (u + 1 + j)) (e - 1) (n - 1 - u)
    rw [show (sumN (n - 1 - u) fun j => if u + 1 + j = u + e then F u (u + 1 + j) else 0) = sumN (n - 1 - u) fun p => if e - 1 = p then F u (u + 1 + p) else 0 from
      sumN_congr fun j _ => by
        by_cases h : e - 1 = j
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)], h1, show u + 1 + (e - 1) = u + e by omega]
    by_cases h : u < n - e
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  rw [sumN_congr h]
  rcases Nat.lt_or_ge n e with h2 | h2
  · rw [show n - e = 0 by omega, sumN_congr (G := fun _ => 0) fun u _ => ite_eq_right (Nat.not_lt_zero u), sumN_zero]; rfl
  · have h3 := sumN_split (fun u => if u < n - e then F u (u + e) else 0) (n - e) e
    rw [show n - e + e = n by omega] at h3
    rw [h3, sumN_congr (G := fun u => F u (u + e)) fun u hu => ite_eq_left hu, sumN_congr (n := e) (G := fun _ => 0) fun u _ => ite_eq_right (by omega), sumN_zero, Nat.add_zero]
theorem mul_ite_add (s : Nat) (P Q : Prop) [Decidable P] [Decidable Q] : s * ((if P then 1 else 0) + if Q then 1 else 0) = (if P then s else 0) + if Q then s else 0 := by
  split <;> split <;> omega
end BookCrossing.Every
