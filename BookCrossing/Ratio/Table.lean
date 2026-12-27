import BookCrossing.Ratio.Wider
/-!
# The sizes of the groups in the formula `saving`

Let `n = 3 b - d`. One group of the second part has `b - short d i` vertices, and the other two have `gap2 d i` and `gap1 d i` vertices more. The number of pairs of vertices in the same group is larger than `⌊(n - 1) (n - 2) / 6⌋`, and the difference is `more d i`.
-/
namespace BookCrossing.Ratio
open BookCrossing BookCrossing.Num BookCrossing.Blocks

def short (d i : Nat) : Nat := if d = 0 then i else i + 1
def gap2 : Nat → Nat → Nat
  | 0, 0 => 0 | 0, 1 => 2 | 0, _ => 3
  | 1, 0 => 1 | 1, 1 => 3 | 1, _ => 4
  | _, 0 => 1 | _, 1 => 2 | _, _ => 4
def gap1 : Nat → Nat → Nat
  | 0, 0 => 0 | 0, 1 => 1 | 0, _ => 3
  | 1, 0 => 1 | 1, 1 => 2 | 1, _ => 4
  | _, 0 => 0 | _, 1 => 2 | _, _ => 3
def more : Nat → Nat → Nat
  | _, 0 => 0
  | 0, 1 => 1 | 0, _ => 3
  | 1, 1 => 2 | 1, _ => 5
  | _, 1 => 1 | _, _ => 4

/-- the formula for groups with `b - β`, `b - β + j` and `b - β + j'` vertices -/
def form (a b j j' : Nat) (Q β : Int) (k l : Nat) : Int := (k + l) * (b - β) - (a - 1) * (k * ((k : Int) - j) + l * ((l : Int) - j')) - k * l + (max (bonus j k) (bonus j' l) : Nat) - Q * (a * a - a - 1)
theorem saving_table {m n a b d i : Nat} (hm : m + 2 = 3 * a) (hn : n + d = 3 * b) (hd : d ≤ 2) (hi : i ≤ 2) (hb : 5 ≤ b) (k l : Nat) :
    saving m n i k l = form a b (gap2 d i) (gap1 d i) (more d i) (short d i) k l := by
  obtain ⟨x, hx⟩ : ∃ x, b = x + short d i := ⟨b - short d i, by unfold short; split <;> omega⟩
  have hx3 : n / 3 = x + i := by unfold short at hx; split at hx <;> omega
  have T := tri_thirds (n / 3) (n % 3) (by omega) (by omega)
  rw [show 3 * (n / 3) + n % 3 = n by omega, hx3] at T
  have key : n / 3 - i = x ∧ (n - x + 1) / 2 = x + gap2 d i ∧ (n - x) / 2 = x + gap1 d i ∧ tri x + tri (x + gap1 d i) + tri (x + gap2 d i) = (n - 1) * (n - 2) / 6 + more d i := by
    have t1 := tri_shift x 1
    have t2 := tri_shift x 2
    have t3 := tri_shift x 3
    have t4 := tri_shift x 4
    rw [show tri 1 = 0 from rfl] at t1
    rw [show tri 2 = 1 from rfl] at t2
    rw [show tri 3 = 3 from rfl] at t3
    rw [show tri 4 = 6 from rfl] at t4
    rcases (by omega : (d = 0 ∧ n % 3 = 0) ∨ (d = 1 ∧ n % 3 = 2) ∨ (d = 2 ∧ n % 3 = 1)) with ⟨rfl, r⟩ | ⟨rfl, r⟩ | ⟨rfl, r⟩ <;> rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp only [short, gap2, gap1, more, Nat.add_zero, ite_true, reduceCtorEq, ite_false] at hx ⊢ <;> refine ⟨by omega, by omega, by omega, ?_⟩ <;> rw [T, r] <;>
      (try simp only [Nat.add_zero]) <;> omega
  obtain ⟨k1, k2, k3, k4⟩ := key
  rw [saving_form k1 k2 k3 k4]
  have m3 : ((m / 3 : Nat) : Int) = a - 1 := by omega
  have ex : (x : Int) = b - short d i := by omega
  rw [m3, ex]
  unfold form
  generalize ((max (bonus (gap2 d i) k) (bonus (gap1 d i) l) : Nat) : Int) = M
  grind
theorem table_le {d i : Nat} (hd : d ≤ 2) (hi : i ≤ 2) : gap2 d i ≤ 4 ∧ gap1 d i ≤ 4 ∧ short d i ≤ 3 := by
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;> rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide
/-- the number `bonus` for small differences -/
theorem bonus_low {j : Nat} (hj : j ≤ 4) (q : Nat) : (q : Int) * q - 8 * q - 4 ≤ 4 * (bonus j q : Nat) := by
  have key : ∀ x y : Nat, q ≤ x + 4 → x * x ≤ 4 * y + 3 → (q : Int) * q - 8 * q - 4 ≤ 4 * (y : Nat) := fun x y h1 h2 => by
    have h2' := Int.ofNat_le.2 h2
    push_cast at h2'
    rcases (by omega : q ≤ 8 ∨ 4 ≤ q - 4) with g | g
    · have := Int.mul_nonneg (by omega : (0 : Int) ≤ q) (by omega : (0 : Int) ≤ 8 - q)
      rw [Int.mul_sub] at this; omega
    · have := Int.mul_le_mul (by omega : (q : Int) - 4 ≤ x) (by omega : (q : Int) - 4 ≤ x) (by omega) (by omega)
      have e : ((q : Int) - 4) * (q - 4) = q * q - 8 * q + 16 := by grind
      omega
  rcases Nat.eq_zero_or_pos j with rfl | h
  · have h1 := Nat.mul_le_mul_left (q - 1) (Nat.sub_le q 1)
    rw [Nat.mul_comm (q - 1) q] at h1
    exact key (q - 1) _ (by omega) (by show _ ≤ 4 * (q * (q - 1) / 2) + 3; omega)
  · rw [bonus_pos h]
    exact key (q - j) _ (by omega) (by omega)
/-- **A lower bound for the formula** with the same number of special edges at both corners -/
theorem saving_low {m n a b d i : Nat} (hm : m + 2 = 3 * a) (hn : n + d = 3 * b) (hd : d ≤ 2) (hi : i ≤ 2) (hb : 5 ≤ b) (q : Nat) :
    8 * ((q : Int) * b) - 8 * ((a - 1) * ((q : Int) * q)) + 4 * ((gap2 d i + gap1 d i : Nat) * ((a - 1) * (q : Int))) - 3 * ((q : Int) * q) - 32 * q - 4 - 4 * (more d i * ((a : Int) * a)) ≤ 4 * saving m n i q q := by
  obtain ⟨t1, _, t3⟩ := table_le hd hi
  rw [saving_table hm hn hd hi hb]
  have h1 := bonus_low t1 q
  have h2 := Int.ofNat_le.2 (Nat.le_max_left (bonus (gap2 d i) q) (bonus (gap1 d i) q))
  have h3 := Int.mul_nonneg (by omega : (0 : Int) ≤ q) (by omega : (0 : Int) ≤ 3 - short d i)
  have h4 := Int.mul_nonneg (by omega : (0 : Int) ≤ more d i) (by omega : (0 : Int) ≤ a + 1)
  unfold form
  generalize ((max (bonus (gap2 d i) q) (bonus (gap1 d i) q) : Nat) : Int) = M at *
  push_cast
  grind
end BookCrossing.Ratio
