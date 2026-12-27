import BookCrossing.Wide.Core
import BookCrossing.Wide.Even
import BookCrossing.Wide.Start
import BookCrossing.Wide.Range
/-!
# The error term for `m ≡ 1 (mod 3)` and all `m ≤ n`

`crossing_number_one_mod_three_all`: there is a constant `C` such that the difference between the number `U` of crossings of the construction and the crossing number is `n² / (6 m)` up to `C (n + n² / m²)`, for all `m ≤ n` with `m ≡ 1 (mod 3)`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- `10 ^ 24` -/
local notation "𝓔" => (1000000000000000000000000 : Int)

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- **The lower bound for a drawing that is close to the construction**, for `b ≤ 28 a⁴` -/
theorem Close.core (h : Close L a b D sb sa) (hL : 𝓔 ≤ L) (ha : 150091000000000000000000000000 * 150091000000000000000000000000 ≤ a) (ab : 𝓔 * (a : Int) ≤ b) (hb : b ≤ 28 * (a * a * (a * a))) (hm : m + 2 = 3 * a) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) :
    a * a * (tri a (3 * a - m) * tri b (3 * b - n)) ≤ 4 * (a * a * (crossings D : Int)) + 2 * (a * (b * b)) + 6000000000000000 * (b * b + a * a * b) + 96 * (a * a) := by
  have aa := Int.mul_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg a)
  have bb := Int.mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg b)
  have abb := Int.mul_nonneg (Int.natCast_nonneg a) bb
  have aab := Int.mul_nonneg aa (Int.natCast_nonneg b)
  by_cases B0 : 4 * (crossings D : Int) < tri a (3 * a - m) * tri b (3 * b - n)
  · obtain ⟨R, z, aR, _⟩ := h.drw hL ha ab hb hm hn hn2 B0
    rcases dev_cases h.ga_lt z.hX hm with g | ⟨c, hc, t0, t1, t2⟩
    · have k := Int.mul_le_mul_of_nonneg_left (z.even_low g (by omega)) (Int.natCast_nonneg a)
      have e1 : (a : Int) * (a * (2 * (tri a (3 * a - m) * tri b (3 * b - n)))) = 2 * (a * a * (tri a (3 * a - m) * tri b (3 * b - n))) := by grind
      have e2 : (a : Int) * (a * (8 * crossings D) + b * b) = 8 * (a * a * crossings D) + a * (b * b) := by grind
      rw [e1, e2] at k
      omega
    · obtain ⟨p, s, C⟩ := z.cor hc t0 t1 t2
      have k := C.core (by omega) rfl rfl
      have w := Int.mul_nonneg aa (Int.add_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 6) (h.swap_pos (by omega) (by omega) hn (by omega) (by omega))) (SP_nonneg (D := D) (sb := sb) (sa := sa) (a := a) (b := b) (c := c)))
      have sq := Int.mul_nonneg (Int.natCast_nonneg a) (Int.add_nonneg (mul_self_nonneg (2 * (a * ct (OS D sb sa p)) - b)) (mul_self_nonneg (2 * (a * ct (OS (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s)) - b)))
      rw [Int.add_assoc, Int.mul_add, Int.mul_left_comm _ 2] at k
      omega
  · have k := Int.mul_le_mul_of_nonneg_left (Int.not_lt.1 B0) aa
    have e : (a : Int) * a * (4 * crossings D) = 4 * (a * a * crossings D) := Int.mul_left_comm _ _ _
    omega
end
end BookCrossing.Stable

namespace BookCrossing.Wide
open BookCrossing BookCrossing.Stable BookCrossing.Num
/-- from `a` and `b` to `m` and `n` -/
theorem last_num {m n a b U c T C : Int} (hC : 100000000000000000 ≤ C) (hm : m + 2 = 3 * a) (hn2 : 3 * b ≤ n + 2) (ha : 2 ≤ a) (hb : 2 ≤ b) (hT : 4 * U ≤ T)
    (h : a * a * T ≤ 4 * (a * a * c) + 2 * (a * (b * b)) + 6000000000000000 * (b * b + a * a * b) + 96 * (a * a)) :
    6 * (m * m) * U ≤ 6 * (m * m) * c + m * (n * n) + C * (m * m * n + n * n) := by
  have aa := Int.mul_nonneg (by omega : 0 ≤ a) (by omega : 0 ≤ a)
  have mm := Int.mul_nonneg (by omega : 0 ≤ m) (by omega : 0 ≤ m)
  have nn := Int.mul_nonneg (by omega : 0 ≤ n) (by omega : 0 ≤ n)
  have p1 := Int.mul_nonneg (by omega : 0 ≤ m) nn
  have p2 := Int.mul_nonneg mm (by omega : 0 ≤ n)
  have p3 := Int.mul_le_mul_of_nonneg_right hC (by omega : 0 ≤ m * m * n + n * n)
  rcases (by omega : U ≤ c ∨ c + 1 ≤ U) with g | g
  · have := Int.mul_le_mul_of_nonneg_left g (by omega : 0 ≤ 6 * (m * m)); omega
  · -- the difference
    obtain ⟨d, rfl⟩ : ∃ d, U = c + d := ⟨U - c, by omega⟩
    have q1 := Int.mul_le_mul_of_nonneg_left hT aa
    have e1 : a * a * (4 * (c + d)) = 4 * (a * a * c) + 4 * (a * a * d) := by grind
    rw [e1] at q1
    have q2 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul (by omega : m ≤ 3 * a) (by omega : m ≤ 3 * a) (by omega) (by omega)) (by omega : 0 ≤ d)
    have e2 : 3 * a * (3 * a) * d = 9 * (a * a * d) := by grind
    rw [e2] at q2
    -- the main term
    have q3 := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul (by omega : 3 * b - 2 ≤ n) (by omega : 3 * b - 2 ≤ n) (by omega) (by omega)) (by omega : 0 ≤ m)
    have e3 : m * ((3 * b - 2) * (3 * b - 2)) = 27 * (a * (b * b)) - 36 * (a * b) - 18 * (b * b) + 12 * a + 24 * b - 8 := by
      obtain rfl : m = 3 * a - 2 := by omega
      grind
    rw [e3] at q3
    -- the other terms
    have r1 := Int.mul_le_mul (by omega : b ≤ n) (by omega : b ≤ n) (by omega) (by omega)
    have r2 := Int.mul_le_mul (Int.mul_le_mul (by omega : a ≤ m) (by omega : a ≤ m) (by omega) (by omega)) (by omega : b ≤ n) (by omega) mm
    have r3 := Int.mul_le_mul_of_nonneg_right (by have := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ a) (by omega : 0 ≤ a); omega : a ≤ a * a) (by omega : 0 ≤ b)
    have r4 := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ b) aa
    have e4 : 6 * (m * m) * (c + d) = 6 * (m * m) * c + 6 * (m * m * d) := by grind
    rw [e4]
    omega
/-- **The lower bound for large `m` and `K m ≤ n ≤ m⁴`** -/
theorem core_range : ∃ C N K : Nat, ∀ m n : Nat, N ≤ m → K * m ≤ n → n ≤ m * m * (m * m) → m % 3 = 1 → ∀ D : BookDrawing m n 3,
    6 * (m * m) * U m n ≤ 6 * (m * m) * crossings D + m * (n * n) + C * (m * m * n + n * n) := by
  obtain ⟨N, hN⟩ := optimal_close 1000000000000000000000000
  obtain ⟨M, hM⟩ : ∃ M : Nat, M = 150091000000000000000000000000 * 150091000000000000000000000000 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Nat, C = 100000000000000000 := ⟨_, rfl⟩
  refine ⟨C, N + 3 * M, 2000000000000000000000000, fun m n hm hmn hn e D => ?_⟩
  obtain ⟨D', sb, sa, hD, near⟩ := hN m n (by omega) (by omega)
  obtain ⟨a, ha⟩ : ∃ a, a = (m + 2) / 3 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (n + 2) / 3 := ⟨_, rfl⟩
  rw [← ha, ← hb] at near
  have b28 : b ≤ 28 * (a * a * (a * a)) := by
    have h1 : m * m ≤ 3 * a * (3 * a) := Nat.mul_le_mul (by omega) (by omega)
    have h2 := Nat.mul_le_mul h1 h1
    have e1 : 3 * a * (3 * a) * (3 * a * (3 * a)) = 81 * (a * a * (a * a)) := by grind
    have h3 : 1 ≤ a * a * (a * a) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
    omega
  have k := near.core (by decide) (by omega) (by omega) b28 (by omega) (by omega) (by omega)
  have u := floor_any (m := m) (a := a) (by omega) (by omega) (by omega)
  have v := floor_any (m := n) (a := b) (by omega) (by omega) (by omega)
  have uv := Int.mul_le_mul u v (by omega) (Int.le_trans (by omega) u)
  have fin := last_num (m := m) (n := n) (a := a) (b := b) (U := U m n) (C := C) (by omega) (by omega) (by omega) (by omega) (by omega) (by
    refine Int.le_trans (Int.le_of_eq ?_) uv
    unfold U; push_cast; grind) k
  have le := Nat.mul_le_mul_left (6 * (m * m)) (hD D)
  have fin' : 6 * (m * m) * U m n ≤ 6 * (m * m) * crossings D' + m * (n * n) + C * (m * m * n + n * n) := by exact_mod_cast fin
  omega
end BookCrossing.Wide

namespace BookCrossing
/-- **The error term for `m ≡ 1 (mod 3)`.** There is a constant `C` such that `U - ν₃(K_{m,n})` is `n² / (6 m)` up to `C (n + n² / m²)` for all `m ≤ n`, where `U = ⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋`. Both inequalities are multiplied by `6 m²`. -/
theorem crossing_number_one_mod_three_all : ∃ C : Nat, ∀ m n c : Nat, m % 3 = 1 → m ≤ n → IsBookCrossingNumber m n 3 c →
    6 * (m * m) * ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6)) ≤ 6 * (m * m) * c + m * (n * n) + C * (m * m * n + n * n) ∧
    6 * (m * m) * c + m * (n * n) ≤ 6 * (m * m) * ((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6)) + C * (m * m * n + n * n) := Wide.range_all Wide.core_range
end BookCrossing
