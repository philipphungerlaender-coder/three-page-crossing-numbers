/-! # Sums over ranges of integers -/
namespace BookCrossing.Order

/-- `∑ i < n, F i` -/
def S : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, F => S n F + F n
theorem S_succ (n : Nat) (F : Nat → Int) : S (n + 1) F = S n F + F n := rfl
theorem S_congr {F G : Nat → Int} : ∀ {n : Nat}, (∀ i, i < n → F i = G i) → S n F = S n G
  | 0, _ => rfl
  | n + 1, h => by rw [S_succ, S_succ, S_congr fun i hi => h i (by omega), h n (by omega)]
theorem S_ext {F G : Nat → Int} (h : ∀ i, F i = G i) (n : Nat) : S n F = S n G := S_congr fun i _ => h i
theorem S_zero : ∀ n, S n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by rw [S_succ, S_zero n]; rfl
theorem S_eq_zero {F : Nat → Int} {n : Nat} (h : ∀ i, i < n → F i = 0) : S n F = 0 := (S_congr h).trans (S_zero n)
theorem S_add (F G : Nat → Int) : ∀ n, S n (fun i => F i + G i) = S n F + S n G
  | 0 => rfl
  | n + 1 => by simp only [S_succ, S_add F G n]; omega
theorem S_sub (F G : Nat → Int) : ∀ n, S n (fun i => F i - G i) = S n F - S n G
  | 0 => rfl
  | n + 1 => by simp only [S_succ, S_sub F G n]; omega
theorem S_mul (c : Int) (F : Nat → Int) : ∀ n, S n (fun i => c * F i) = c * S n F
  | 0 => by simp [S]
  | n + 1 => by simp only [S_succ, S_mul c F n]; grind
theorem S_mul_right (c : Int) (F : Nat → Int) (n : Nat) : S n (fun i => F i * c) = S n F * c := by
  rw [S_ext (fun i => Int.mul_comm (F i) c), S_mul, Int.mul_comm]
theorem S_comm (F : Nat → Nat → Int) (n : Nat) : ∀ m, S m (fun i => S n fun j => F i j) = S n fun j => S m fun i => F i j
  | 0 => (S_zero n).symm
  | m + 1 => by simp only [S_succ]; rw [S_comm F n m, ← S_add]
theorem S_single {j : Nat} (F : Nat → Int) : ∀ {n : Nat}, j < n → S n (fun i => if i = j then F i else 0) = F j
  | n + 1, h => by
    rw [S_succ]
    by_cases e : n = j
    · rw [ite_eq_left e, e, S_eq_zero fun i hi => ite_eq_right (by omega)]; omega
    · rw [ite_eq_right e, S_single F (by omega)]; omega
theorem S_single_eq {j n : Nat} {F : Nat → Int} (h : j < n) (h0 : ∀ i, i < n → i ≠ j → F i = 0) : S n F = F j := by
  rw [← S_single F h]
  apply S_congr; intro i hi
  by_cases e : i = j
  · rw [ite_eq_left e]
  · rw [ite_eq_right e, h0 i hi e]
theorem S_nonneg {F : Nat → Int} : ∀ {n : Nat}, (∀ i, i < n → 0 ≤ F i) → 0 ≤ S n F
  | 0, _ => Int.le_refl _
  | n + 1, h => Int.add_nonneg (S_nonneg fun i hi => h i (by omega)) (h n (by omega))
theorem S_mono {F G : Nat → Int} : ∀ {n : Nat}, (∀ i, i < n → F i ≤ G i) → S n F ≤ S n G
  | 0, _ => Int.le_refl _
  | n + 1, h => Int.add_le_add (S_mono fun i hi => h i (by omega)) (h n (by omega))
/-- a vanishing sum of nonnegative terms -/
theorem S_nonneg_zero {F : Nat → Int} : ∀ {n : Nat}, (∀ i, i < n → 0 ≤ F i) → S n F = 0 → ∀ i, i < n → F i = 0
  | n + 1, h, h0, i, hi => by
    have h1 : 0 ≤ S n F := S_nonneg fun i hi => h i (by omega)
    have h2 := h n (by omega)
    rw [S_succ] at h0
    by_cases e : i = n
    · subst e; omega
    · exact S_nonneg_zero (n := n) (fun i hi => h i (by omega)) (by omega) i (by omega)
theorem S_succ' (F : Nat → Int) : ∀ n, S (n + 1) F = F 0 + S n fun i => F (i + 1)
  | 0 => by simp [S]
  | n + 1 => by rw [S_succ, S_succ' F n, S_succ]; omega
theorem S_append (F : Nat → Int) (a : Nat) : ∀ b, S (a + b) F = S a F + S b fun i => F (a + i)
  | 0 => by simp [S]
  | b + 1 => by rw [← Nat.add_assoc, S_succ, S_append F a b, S_succ]; omega
theorem S_const (c : Int) : ∀ n : Nat, S n (fun _ => c) = n * c
  | 0 => by simp [S]
  | n + 1 => by rw [S_succ, S_const c n, Int.natCast_add]; grind
theorem S_product (F G : Nat → Int) (m n : Nat) : S m (fun i => S n fun j => F i * G j) = S m F * S n G := by
  rw [S_ext (fun i => S_mul (F i) G n), S_mul_right]
end BookCrossing.Order
