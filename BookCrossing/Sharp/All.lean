import BookCrossing.Sharp.Values
import BookCrossing.Value.SmallB
/-!
# The 3-page crossing number of `K_{m,n}` for all large `m ≤ n ≤ (2 - 1 / K) m`
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- the case that two vertices are missing in the same group of exactly one part -/
theorem one_small : OneSmall := by
  intro K hK
  refine ⟨1200 * (2 * K) + 2 * K * (6 * 2000000 + 28 * (2000000 * 2000000 * 2000000)), 1000000 * (2 * K), fun m n L a b D sb sa h hL ha hb r1 r2 hm hn hX hY hM hI c g g1 g2 g3 g4 => ?_⟩
  have ab : a ≤ 2 * b := Nat.le_of_mul_le_mul_left (by rw [Nat.mul_left_comm]; omega : K * a ≤ K * (2 * b)) hK
  have ba : b ≤ 2 * a := Nat.le_of_mul_le_mul_left (by rw [Nat.mul_left_comm]; omega : K * b ≤ K * (2 * a)) hK
  have p1 : 2 * b ≤ 2 * K * b := Nat.mul_le_mul_right b (by omega)
  have p2 : 2 * a ≤ 2 * K * a := Nat.mul_le_mul_right a (by omega)
  have e1 : ((2 * K : Nat) : Int) * (2 * a - b) = 2 * (2 * ((K * a : Nat) : Int) - ((K * b : Nat) : Int)) := by
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]; grind
  have e2 : ((2 * K : Nat) : Int) * (2 * b - a) = 2 * (2 * ((K * b : Nat) : Int) - ((K * a : Nat) : Int)) := by
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]; grind
  have C : Coarse L a b (2 * K) 2000000 D sb sa :=
    { near := h, hk := by omega, hL := hL, hm := hm, hn := hn, ha := by omega, hb := by omega, xa := hX, xb := hY, hI := hI, hM := hM,
      a0 := by omega, b0 := by omega, r1 := by rw [e1]; omega, r2 := by omega, r1' := by rw [e2]; omega, r2' := by omega }
  rcases c with ⟨c1, c2⟩ | ⟨c1, c2⟩
  · exact C.small_b' c1 c2 g1 g3
  · exact C.small_a' c1 c2 g2 g4

/-- **The exact values.** For every `K` there is an `N` such that for all `m` and `n` with `N ≤ m ≤ n ≤ (2 - 1 / K) m`, the 3-page crossing number of `K_{m,n}` is
`⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋ - gain m n`. -/
theorem exact_values (K : Nat) : ∃ N : Nat, ∀ m n c : Nat, N ≤ m → m ≤ n → K * n + m ≤ 2 * (K * m) → IsBookCrossingNumber m n 3 c →
    c + gain m n = (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) := exact_values_of one_small K
end BookCrossing.Stable
