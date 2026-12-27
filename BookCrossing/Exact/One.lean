import BookCrossing.Exact.Corner
import BookCrossing.Exact.Few
import BookCrossing.Exact.Large
import BookCrossing.Exact.Two
/-! # One group with two vertices less, `m % 3 = n % 3 = 1` -/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- `A_c` has `a - 2` vertices, no group of the second part has less than `b - 1`, and `B_{c+1}` is not the only one with `b` vertices. -/
theorem Few.one (h : Few 2000000 L a b D sb sa) {s : Int} (z : Sized L a b s) (hL : 1000 ≤ L) (hm : m + 2 = 3 * a) (hn : n + 2 = 3 * b) {c : Nat} (hc : c < 3) (t0 : dev (ga sa) a c = -2) (hu : ∀ j, j < 3 → -1 ≤ dev (gb sb) b j)
    (hu' : dev (gb sb) b (pl c 2) = 0 ∨ dev (gb sb) b c = 0 ∧ dev (gb sb) b (pl c 1) = -1 ∧ dev (gb sb) b (pl c 2) = -1) {g : Int} (g1 : (b : Int) - 1 ≤ g) (g2 : 2 * (b : Int) - a - 2 ≤ g) :
    tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D + 4 * g := by
  obtain ⟨h, hX, hY, hM, hI⟩ := h
  have pp := pl_12 hc
  have c1 := pl_lt c 1
  have c2 := pl_lt c 2
  have z1 := z.a0
  have z2 := z.b0
  have z3 := z.s1
  have z4 := z.s2
  have z5 := z.s3
  have z6 := z.s4
  have z7 := z.s0
  rw [KC_val] at z3 z4 z5 z6
  have sX := rot3 (dev (ga sa) a) hc
  rw [dev_sum h.ga_lt a] at sX
  have sY := rot3 (dev (gb sb) b) hc
  rw [dev_sum (gb_lt sb) b] at sY
  have ej' := fun j (hj : j < 3) => dev_neg hX hj
  have hj' := fun j (hj : j < 3) => dev_neg hY hj
  have t1 : dev (ga sa) a (pl c 1) = 0 := by have := ej' _ c1; have := ej' _ c2; omega
  have t2 : dev (ga sa) a (pl c 2) = 0 := by have := ej' _ c1; have := ej' _ c2; omega
  have h0 : (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) = 0 := by
    have k : sqd (gb sb) b = dev (gb sb) b c * dev (gb sb) b c + dev (gb sb) b (pl c 1) * dev (gb sb) b (pl c 1) + dev (gb sb) b (pl c 2) * dev (gb sb) b (pl c 2) := (rot3 (fun j => dev (gb sb) b j * dev (gb sb) b j) hc).symm
    have v0 := hu _ hc
    have v1 := hu _ c1
    have v2 := hu _ c2
    have w0 := hj' _ hc
    have w1 := hj' _ c1
    have w2 := hj' _ c2
    have e : sqd (gb sb) b - (3 * b - n) = 0 := by
      rw [k]
      rcases (by omega : dev (gb sb) b c = 0 ∨ dev (gb sb) b c = -1) with r0 | r0 <;> rcases (by omega : dev (gb sb) b (pl c 1) = 0 ∨ dev (gb sb) b (pl c 1) = -1) with r1 | r1 <;>
        rcases (by omega : dev (gb sb) b (pl c 2) = 0 ∨ dev (gb sb) b (pl c 2) = -1) with r2 | r2 <;> rw [r0, r1, r2] at sY <;> rw [r0, r1, r2] <;> omega
    rw [e, Int.mul_zero]
  -- a bound for both numbers
  obtain ⟨μ, μa, μb, μ1⟩ : ∃ μ : Int, μ ≤ a ∧ μ ≤ b ∧ (μ = a ∨ μ = b) := by
    rcases Int.le_total (a : Int) b with r | r
    · exact ⟨a, Int.le_refl _, r, Or.inl rfl⟩
    · exact ⟨b, r, Int.le_refl _, Or.inr rfl⟩
  -- the value of the special edges, and what is left over
  obtain ⟨V0, S, hV, hS, vs⟩ : ∃ V0 S : Int, V0 = -b + a * (dev (gb sb) b (pl c 2) + 1) - 2 * dev (gb sb) b (pl c 2) - 1 ∧ 0 ≤ S ∧
      (V0 = a - b - 1 ∧ S = 0 ∨ V0 = 1 - b ∧ S = μ - 1 ∧ dev (gb sb) b c = 0 ∧ dev (gb sb) b (pl c 1) = -1 ∧ dev (gb sb) b (pl c 2) = -1) := by
    rcases hu' with r | r
    · exact ⟨_, 0, rfl, Int.le_refl 0, Or.inl ⟨by rw [r]; omega, rfl⟩⟩
    · exact ⟨_, μ - 1, rfl, by omega, Or.inr ⟨by rw [r.2.2]; omega, rfl, r⟩⟩
  have eL := h.GL_ge hL (by omega) (by omega) (by omega) (by omega) hX hY z.s0 z.s0 z.sa z.sb (G := 2 * μ - 2 * s - 6) (by omega) (by omega) (by omega) (by omega) (by omega)
  have eR := h.GR_ge hL (by omega) (by omega) (by omega) (by omega) hX hY z.s0 z.s0 z.sa z.sb (G := 2 * μ - 2 * s - 6) (by omega) (by omega) (by omega) (by omega) (by omega)
  have three : ∀ q : Fin n, gb sb q = c ∨ gb sb q = pl c 1 ∨ gb sb q = pl c 2 := fun q => by
    have := gb_lt sb q
    have : pl c 1 = (c + 1) % 3 := rfl
    have : pl c 2 = (c + 2) % 3 := rfl
    omega
  have cL : ∀ q : Fin n, (gb sb q = pl c 1 ∧ corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 2)) = V0) ∨
      μ - 1 ≤ corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 2)) := fun q => by
    rcases three q with r | r | r
    · right; rw [r]; exact corner_zero (by omega) μa μb (hj' _ c1) (hu _ c1) (hj' _ hc) (ej' _ c1) t2
    · left; refine ⟨r, ?_⟩; rw [r, pp.1, pp.2.1, corner_eq, t0, t2, hV]; grind
    · right; rw [r, pp.2.2.1, pp.2.2.2]; exact corner_zero (by omega) μa μb (hj' _ hc) (hu _ hc) (hj' _ c2) (ej' _ hc) t1
  have cR : ∀ q : Fin n, (gb sb q = c ∧ corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 2)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (gb sb q)) = V0) ∨
      μ - 1 ≤ corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 2)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (gb sb q)) := fun q => by
    rcases three q with r | r | r
    · left; refine ⟨r, ?_⟩; rw [r, corner_eq, t0, t1, hV]; grind
    · right; rw [r, pp.1, pp.2.1]; exact corner_zero (by omega) μa μb (hj' _ hc) (hu _ hc) (hj' _ c1) (ej' _ c2) t1
    · right; rw [r, pp.2.2.1, pp.2.2.2]; exact corner_zero (by omega) μa μb (hj' _ c1) (hu _ c1) (hj' _ c2) (ej' _ hc) t2
  refine h.finish (by omega) (by omega) hX hY (V0 := V0) (δ := 2 * μ - b - 2 * s - 5) (S := S) hM hI h0 (j := pl c 1) (fun q p r => ?_) (fun q p r => ?_) (fun q p r _ lp jq => ?_) ?_ ?_ ?_ ?_
  · rcases eL q p r with k | k <;> rcases cL q with k' | k' <;> first | exact Or.inl ⟨⟨k.1, k.2.1, k'.1⟩, by omega⟩ | (right; omega)
  · rw [pp.2.1]
    rcases eR q p r with k | k <;> rcases cR q with k' | k' <;> first | exact Or.inl ⟨⟨k.1, k.2.1, k'.1⟩, by omega⟩ | (right; omega)
  · rcases vs with v | ⟨_, v1, v2, v3, v4⟩
    · have := slack_nonneg (D := D) hX hY; omega
    · rw [v1]
      exact h.corner_slack hm hX hY hI hc t0 t1 t2 v2 v3 v4 r (by rw [ol_iff r, jq, pp.1]) lp (by omega) (by omega)
  · rw [KC_val]; omega
  · omega
  · omega
  · omega
end
end BookCrossing.Stable
