import BookCrossing.Exact.Both
import BookCrossing.Exact.Mirror
import BookCrossing.Exact.One
/-! # The lower bound for `m % 3 = n % 3 = 1` -/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
theorem mir_dev_a (h : Close L a b D sb sa) {i : Nat} (hi : i < 3) : dev (ga fun s => 6 - sa s) a i = dev (ga sa) a (2 - i) := by unfold dev; rw [mir_gsa h hi]
theorem mir_dev_b (h : Close L a b D sb sa) {j : Nat} (hj : j < 3) : dev (gb fun v => 6 - sb v) b j = dev (gb sb) b ((3 - j) % 3) := by unfold dev; rw [mir_gsb h hj]

/-- **Two vertices are missing in one group of the first part**, and in no group of the second part. -/
theorem Few.one_a (h : Few 2000000 L a b D sb sa) {s : Int} (z : Sized L a b s) (hL : 1000 ≤ L) (hm : m + 2 = 3 * a) (hn : n + 2 = 3 * b) (ei : ∃ c, c < 3 ∧ dev (ga sa) a c = -2) (hu : ∀ j, j < 3 → -1 ≤ dev (gb sb) b j)
    {g : Int} (g1 : (b : Int) - 1 ≤ g) (g2 : 2 * (b : Int) - a - 2 ≤ g) : tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D + 4 * g := by
  obtain ⟨c, hc, t0⟩ := ei
  have sY := rot3 (dev (gb sb) b) hc
  rw [dev_sum (gb_lt sb) b] at sY
  have c1 := pl_lt c 1
  have c2 := pl_lt c 2
  have v0 := hu _ hc
  have v1 := hu _ c1
  have v2 := hu _ c2
  have w0 := dev_neg h.hY hc
  have w1 := dev_neg h.hY c1
  have w2 := dev_neg h.hY c2
  by_cases k : dev (gb sb) b (pl c 1) = 0 ∧ dev (gb sb) b c = -1 ∧ dev (gb sb) b (pl c 2) = -1
  · -- the mirror image
    have h' := h.mir
    have := h'.one z hL hm hn (c := 2 - c) (by omega) (by rw [mir_dev_a h.near (by omega), (by omega : 2 - (2 - c) = c)]; exact t0)
      (fun j hj => by rw [mir_dev_b h.near hj]; exact hu _ (Nat.mod_lt _ (by decide)))
      (by
        refine Or.inr ?_
        rw [mir_dev_b h.near (by omega), mir_dev_b h.near (pl_lt _ _), mir_dev_b h.near (pl_lt _ _)]
        rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
        · exact ⟨k.1, k.2.1, k.2.2⟩
        · exact ⟨k.1, k.2.1, k.2.2⟩
        · exact ⟨k.1, k.2.1, k.2.2⟩) g1 g2
    rwa [crossings_mir] at this
  · exact h.one z hL hm hn hc t0 hu (by omega) g1 g2
/-- **Two vertices are missing in one group of the second part**, and in no group of the first part. -/
theorem Few.one_b (h : Few 2000000 L a b D sb sa) {s : Int} (z : Sized L a b s) (hL : 1000 ≤ L) (hm : m + 2 = 3 * a) (hn : n + 2 = 3 * b) (ej : ∃ c, c < 3 ∧ dev (gb sb) b c = -2) (ht : ∀ i, i < 3 → -1 ≤ dev (ga sa) a i)
    {g : Int} (g1 : (a : Int) - 1 ≤ g) (g2 : 2 * (a : Int) - b - 2 ≤ g) : tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D + 4 * g := by
  have e : ∀ i, i < 3 → dev (ga (tsa sb)) b i = dev (gb sb) b ((i + 1) % 3) := fun i hi => by unfold dev; rw [tur_gsa h.near hi]
  have k := h.tur.one_a z.swap hL hn hm (by
    obtain ⟨c, hc, h2⟩ := ej
    refine ⟨(c + 2) % 3, Nat.mod_lt _ (by decide), ?_⟩
    rw [e _ (Nat.mod_lt _ (by decide)), (by omega : ((c + 2) % 3 + 1) % 3 = c)]; exact h2) (fun j hj => by unfold dev; rw [tur_gsb h.near]; exact ht j hj) g1 g2
  rw [crossings_tur h.near h.hI, Int.mul_comm] at k
  exact k

/-- **The remainders (1, 1).** -/
theorem Close.low_both (h : Close L a b D sb sa) {s : Int} (z : Sized L a b s) (hL : 1000000 ≤ L) (hm : m + 2 = 3 * a) (hn : n + 2 = 3 * b) {g : Int} (g1 : (a : Int) - 1 ≤ g) (g2 : (b : Int) - 1 ≤ g)
    (g3 : 2 * (a : Int) - b - 2 ≤ g) (g4 : 2 * (b : Int) - a - 2 ≤ g) : tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D + 4 * g := by
  have z1 := z.a0
  have z2 := z.b0
  have z3 := z.s1
  have z4 := z.s2
  have z5 := z.s0
  rw [KC_val] at z3 z4
  by_cases hc : 4 * (crossings D : Int) ≤ tri a (3 * a - m) * tri b (3 * b - n)
  · have f := h.coarse hL (by omega) (by omega) (by omega) (by omega) (by have := z.ab; omega) (by have := z.ba; omega) z1 z2 hc
    rcases dev_cases h.ga_lt f.hX hm with d1 | ⟨i, hi, d1, _⟩ <;> rcases dev_cases (gb_lt sb) f.hY hn with d2 | ⟨j, hj, d2, _⟩
    · have := f.none z (by omega) (by omega) (by omega) d1 d2
      rw [KC_val] at this; omega
    · exact f.one_b z (by omega) hm hn ⟨j, hj, d2⟩ d1 g1 g3
    · exact f.one_a z (by omega) hm hn ⟨i, hi, d1⟩ d2 g2 g4
    · have := f.both z (by omega) (by omega) (by omega) hi hj d1 d2
      omega
  · omega
end
end BookCrossing.Stable
