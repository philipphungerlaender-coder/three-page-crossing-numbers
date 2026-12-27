import BookCrossing.Order.Dual
/-! # Sums over intervals, and permutations of the terms -/
namespace BookCrossing.Order

/-- the sum over consecutive intervals -/
theorem S_blocks {l : Nat → Nat} (F : Nat → Int) (h0 : l 0 = 0) : ∀ k, (∀ e, e < k → l e ≤ l (e + 1)) → S (l k) F = S k fun e => S (l (e + 1) - l e) fun u => F (l e + u)
  | 0, _ => by rw [h0]; rfl
  | k + 1, h => by
    have h1 := h k (by omega)
    rw [S_succ, ← S_blocks F h0 k fun e he => h e (by omega), ← S_append, Nat.add_sub_cancel' h1]
/-- a part of a sum of nonnegative terms -/
theorem S_part {F : Nat → Int} {l p n : Nat} (h : l + p ≤ n) (hF : ∀ i, i < n → 0 ≤ F i) : S p (fun u => F (l + u)) ≤ S n F := by
  obtain ⟨e, rfl⟩ : ∃ e, n = l + p + e := ⟨n - (l + p), by omega⟩
  rw [S_append, S_append]
  have h1 : 0 ≤ S l F := S_nonneg fun i hi => hF i (by omega)
  have h2 : 0 ≤ S e fun i => F (l + p + i) := S_nonneg fun i hi => hF _ (by omega)
  omega
/-- parts of the same length in consecutive intervals -/
theorem S_parts {F : Nat → Int} {r l : Nat → Nat} {p : Nat} : ∀ k, (∀ e, e < k → r e ≤ l e ∧ l e + p ≤ r (e + 1)) → (∀ i, i < r k → 0 ≤ F i) → S k (fun e => S p fun u => F (l e + u)) ≤ S (r k) F
  | 0, _, hF => S_nonneg hF
  | k + 1, h, hF => by
    have h1 := h k (by omega)
    have h2 := S_parts k (fun e he => h e (by omega)) fun i hi => hF i (by omega)
    have h3 := S_part (F := fun i => F (r k + i)) (l := l k - r k) (p := p) (n := r (k + 1) - r k) (by omega) fun i hi => hF _ (by omega)
    have h4 := S_append F (r k) (r (k + 1) - r k)
    rw [Nat.add_sub_cancel' (by omega)] at h4
    rw [S_ext (G := fun u => F (l k + u)) (fun u => by rw [show r k + (l k - r k + u) = l k + u by omega]) p] at h3
    rw [S_succ, h4]
    omega
/-- the number of elements of an interval -/
theorem S_count (l r : Nat) : ∀ n, S n (fun w => if l ≤ w ∧ w < r then 1 else 0) = ((min n r - l : Nat) : Int)
  | 0 => by rw [Nat.zero_min, Nat.zero_sub]; rfl
  | n + 1 => by rw [S_succ, S_count l r n]; split <;> omega
/-- a cyclic shift of the terms -/
theorem S_rot {y n : Nat} (hy : y ≤ n) (G : Nat → Int) : S n (fun b => G (if y ≤ b then b - y else b + n - y)) = S n G := by
  obtain ⟨e, rfl⟩ : ∃ e, n = y + e := ⟨n - y, by omega⟩
  rw [S_append, Nat.add_comm y e, S_append]
  rw [S_congr (n := y) (G := fun i => G (e + i)) fun b hb => by rw [ite_eq_right (by omega), show b + (e + y) - y = e + b by omega],
    S_ext (G := G) (fun b => by rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]) e]
  omega

theorem S_single2 {c z a b : Nat} (hc : c < a) (hz : z < b) (F : Nat → Nat → Int) : S a (fun c' => S b fun z' => if c = c' ∧ z = z' then F c' z' else 0) = F c z := by
  rw [S_single_eq hc fun i _ hne => S_eq_zero fun z' _ => ite_eq_right fun h => hne h.1.symm, S_single_eq hz fun i _ hne => ite_eq_right fun h => hne h.2.symm, ite_eq_left ⟨rfl, rfl⟩]
/-- A double sum does not change if we permute its terms. -/
theorem S_perm2 {m n : Nat} {f g : Nat → Nat → Nat} (hf : ∀ i j, i < m → j < n → f i j < m ∧ g i j < n)
    (hi : ∀ i j i' j', i < m → j < n → i' < m → j' < n → f i j = f i' j' → g i j = g i' j' → i = i' ∧ j = j') (G : Nat → Nat → Int) :
    S m (fun i => S n fun j => G (f i j) (g i j)) = S m fun c => S n fun z => G c z := by
  -- the number of pairs with the values `c` and `z`
  obtain ⟨N, hN⟩ : ∃ N : Nat → Nat → Int, N = fun c z => S m fun i => S n fun j => if f i j = c ∧ g i j = z then 1 else 0 := ⟨_, rfl⟩
  have key : ∀ H : Nat → Nat → Int, S m (fun i => S n fun j => H (f i j) (g i j)) = S m fun c => S n fun z => H c z * N c z := fun H => by
    rw [S_congr fun i hi => S_congr fun j hj => (S_single2 (hf i j hi hj).1 (hf i j hi hj).2 H).symm, S_swap4 (fun i j c z => if f i j = c ∧ g i j = z then H c z else 0)]
    apply S_ext; intro c
    apply S_ext; intro z
    rw [hN, ← S_mul2]
    apply S_ext; intro i
    apply S_ext; intro j
    split <;> simp
  have h1 : ∀ c z, N c z ≤ 1 := fun c z => by
    rw [hN]
    by_cases h : ∃ i j, i < m ∧ j < n ∧ f i j = c ∧ g i j = z
    · obtain ⟨i, j, h2, h3, h4, h5⟩ := h
      refine Int.le_of_eq ?_
      dsimp only
      rw [S_congr (G := fun i' => S n fun j' => if i = i' ∧ j = j' then 1 else 0) fun i' hi' => S_congr fun j' hj' => ?_]
      · exact S_single2 h2 h3 fun _ _ => 1
      · by_cases e : i = i' ∧ j = j'
        · rw [ite_eq_left e, ← e.1, ← e.2, ite_eq_left ⟨h4, h5⟩]
        · rw [ite_eq_right e, ite_eq_right fun e' => e (hi i j i' j' h2 h3 hi' hj' (h4.trans e'.1.symm) (h5.trans e'.2.symm))]
    · dsimp only
      rw [S_zero2 fun i j hi hj => ite_eq_right fun e => h ⟨i, j, hi, hj, e⟩]; decide
  have h2 : S m (fun c => S n fun z => 1 - N c z) = 0 := by
    have h3 := key fun _ _ => 1
    simp only [Int.one_mul] at h3
    rw [S_ext (fun c => S_sub (fun _ => 1) (N c) n) m, S_sub, ← h3]; omega
  have h3 : ∀ c z, c < m → z < n → N c z = 1 := fun c z hc hz => by
    have h4 := S_nonneg_zero (fun c _ => S_nonneg fun z _ => by have := h1 c z; omega) h2 c hc
    have h5 := S_nonneg_zero (fun z _ => by have := h1 c z; omega) h4 z hz
    omega
  rw [key G]
  exact S_congr fun c hc => S_congr fun z hz => by rw [h3 c z hc hz, Int.mul_one]
end BookCrossing.Order
