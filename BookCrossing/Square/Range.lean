import BookCrossing.Square.Full
import BookCrossing.Square.Below
/-!
# The 3-page crossing number of `K_{m,n}` for all large `m ≤ n ≤ 7 m² / 8`

* `lower_wide`: the lower bound for `m = 3 a + 1`
* `exact_wide`: the crossing number
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

/-- `10 ^ 24` -/
local notation "𝓔" => (1000000000000000000000000 : Int)

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- **The lower bound** for all sizes of the groups, for `a² / 2 ≤ b ≤ 21 a² / 8` -/
theorem Close.lower_wide (h : Close L a b D sb sa) {x : Int} (hx : 100000 ≤ x) (hL : 𝓔 ≤ L) (hL2 : 2 * x ≤ L) (ha : 10000000000000 * (𝓔 * (x * x) * (𝓔 * (x * x))) ≤ a) (hab : 𝓔 * (x * x) * a ≤ b)
    (hm : m + 2 = 3 * a) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (r1 : (a : Int) * a ≤ 2 * b) (r2 : 8 * (b : Int) ≤ 21 * (a * a)) :
    ∃ i k l : Nat, Rng m i k l ∧ tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (crossings D : Int) + 4 * wide m n i k l := by
  by_cases B : ∃ i k l : Nat, Rng m i k l ∧ tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (crossings D : Int) + 4 * wide m n i k l
  · exact B
  have xx2 := Int.mul_le_mul hx hx (by decide) (by omega : 0 ≤ x)
  have QQ := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ 𝓔 * (x * x)) (by omega : 0 ≤ 𝓔 * (x * x))
  have xx := Int.mul_le_mul_of_nonneg_right hx (by omega : 0 ≤ x)
  have hax : 100 * x ≤ a := by omega
  have aa : 100 * (a : Int) ≤ a * a := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have B0 : Btr a b (crossings D) (tri a (3 * a - m) * tri b (3 * b - n)) := btr_of_wide hm hn hn2 (by omega) (by omega) r2 fun i k l hi => Int.not_le.1 fun g => B ⟨i, k, l, hi, g⟩
  obtain ⟨R, z, T⟩ := h.drw (by omega) hL ha hab (by omega) hm hn hn2 B0
  have oa := ord_a (D := D) h.ra
  rcases dev_cases h.ga_lt z.hX hm with g | ⟨c, hc, t0, t1, t2⟩
  · exact (z.even g T.t2 B0).elim
  · have e1 : 1 ≤ gs (ga sa) (pl c 1) := by unfold dev at t1; omega
    have e2 : 1 ≤ gs (ga sa) (pl c 2) := by unfold dev at t2; omega
    unfold gs at e1 e2
    obtain ⟨v, hv⟩ := su_exists (P := fun s => Nat.beq (ga sa s) (pl c 2)) e2
    obtain ⟨r, r1', r2'⟩ := oa.exists_first v
    obtain ⟨v', hv'⟩ := su_exists (P := fun s => Nat.beq (ga sa s) (pl c 1)) e1
    obtain ⟨s, s1, s2⟩ := oa.rev.exists_first v'
    exact (⟨z, hc, t0, t1, t2, (Int.neg_neg _).symm, (Int.neg_neg _).symm, (Int.neg_neg _).symm, r1'.trans (beq_iff.1 hv), r2', s1.trans (beq_iff.1 hv'), s2⟩ :
      Cor R L a b D sb sa c (-dev (gb sb) b c) (-dev (gb sb) b (pl c 1)) (-dev (gb sb) b (pl c 2)) r s).full T hx hax hL2 r1 r2
end
/-- from `m² < 5 n` and `8 n ≤ 7 m²` to the numbers `a` and `b` -/
theorem range_num {m n a b : Nat} (hm : m + 2 = 3 * a) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (h1 : m * m < 5 * n) (h2 : 8 * n ≤ 7 * (m * m)) (ha : 10 ≤ a) : a * a ≤ 2 * b ∧ 8 * b ≤ 21 * (a * a) := by
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
  obtain rfl : m = 3 * x + 1 := by omega
  have e1 : (3 * x + 1) * (3 * x + 1) = 9 * (x * x) + 6 * x + 1 := by grind
  have e2 : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by grind
  have e3 := Nat.mul_le_mul_right x (by omega : 9 ≤ x)
  rw [e1] at h1 h2
  rw [e2]
  omega
/-- **The lower bound** for `m = 3 a + 1` and `n ≤ 7 m² / 8` -/
theorem lower_wide : ∃ N : Nat, ∀ m n : Nat, N ≤ m → m ≤ n → 8 * n ≤ 7 * (m * m) → m % 3 = 1 → ∀ D : BookDrawing m n 3,
    ∃ i k l : Nat, Rng m i k l ∧ (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ (crossings D : Int) + wide m n i k l := by
  obtain ⟨N1, h1⟩ := lower_below 1 5
  obtain ⟨N2, h2⟩ := optimal_close 1000000000000000000000000
  obtain ⟨Q, hQ⟩ : ∃ Q : Nat, Q = 10000000000000 * (1000000000000000000000000 * (100000 * 100000) * (1000000000000000000000000 * (100000 * 100000))) := ⟨_, rfl⟩
  refine ⟨N1 + N2 + 3 * Q + 100, fun m n hm hmn hn e1 D => ?_⟩
  by_cases r : 5 * n ≤ m * m
  · obtain ⟨k, l, h⟩ := h1 m n (by omega) hmn (by omega) (by omega) e1 D
    -- `n` is not too large
    obtain ⟨k', l', k1, l1, h'⟩ := w_third (m := m) (n := n) (by omega) (by
      obtain ⟨s, hs⟩ : ∃ s, s = m / 3 := ⟨_, rfl⟩
      have e6 : m = 3 * s + 1 := by omega
      have e7 : m * m = 9 * (s * s) + 6 * s + 1 := by rw [e6]; grind
      have k3 := Nat.mul_le_mul_right s (by omega : 30 ≤ s)
      rw [← hs]; omega) k l
    refine ⟨0, k', l', ⟨by decide, fun _ => ⟨k1, l1⟩, by omega, by omega⟩, ?_⟩
    rw [wide_zero m n k' l' (by omega)]; omega
  · obtain ⟨D', sb, sa, hD, near⟩ := h2 m n (by omega) (by omega)
    obtain ⟨a, ha⟩ : ∃ a, a = (m + 2) / 3 := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = (n + 2) / 3 := ⟨_, rfl⟩
    rw [← ha, ← hb] at near
    obtain ⟨r1, r2⟩ := range_num (m := m) (n := n) (a := a) (b := b) (by omega) (by omega) (by omega) (by omega) hn (by omega)
    have aa := Nat.mul_le_mul_right a (by omega : Q ≤ a)
    rw [hQ] at aa
    have r1' := Int.ofNat_le.2 r1
    have r2' := Int.ofNat_le.2 r2
    push_cast at r1' r2'
    obtain ⟨i, k, l, hi, h⟩ := near.lower_wide (x := 100000) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) r1' r2'
    refine ⟨i, k, l, hi, Int.le_trans (from_tri' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h) ?_⟩
    have := hD D
    omega
end BookCrossing.Stable
