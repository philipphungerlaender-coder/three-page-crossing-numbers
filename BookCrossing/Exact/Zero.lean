import BookCrossing.Exact.Two
/-! # The lower bound if neither of the two numbers leaves the remainder 1 modulo 3 -/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem corner_nonneg {a b h0 h1 e1 e2 : Int} (ha : 1 ≤ a) (hb : 1 ≤ b) (h1' : h1 ≤ 0) (h1'' : -1 ≤ h1) (h0' : h0 ≤ 0) (e1' : e1 ≤ 0) (e2' : e2 ≤ 0) (e2'' : -1 ≤ e2) :
    0 ≤ corner a b h0 h1 e1 e2 ∧ (h1 = -1 ∨ a - 1 ≤ corner a b h0 h1 e1 e2) := by
  refine ⟨corner_one ha hb h1' h1'' h0' e1' e2'' e2', ?_⟩
  rcases (by omega : h1 = -1 ∨ h1 = 0) with r | r
  · exact Or.inl r
  · exact Or.inr (corner_far (by omega) r h0' e1' e2'')

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- the lower bound for the remainders 0 and 2, if all edges that are not corners cost `μ - 1` more -/
theorem Close.zero (h : Close L a b D sb sa) (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 1) (hn2 : 3 * b ≤ n + 1) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0) {C μ : Int} (hM : MM D sb sa ≤ C) (hI : ∀ q p, IV D sb sa q p = false) (hμ : μ ≤ a) (hC : KC C ≤ 4 * (μ - 1))
    (eL : ∀ q p, OL (gb sb) (ga sa) (off D sb sa) q p = true →
      (lf (LB D sb) q = 0 ∧ lf (LA D sa) p = 0 ∧ corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 2)) ≤ GL a b D sb sa q p) ∨
      corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 2)) + (μ - 1) ≤ GL a b D sb sa q p)
    (eR : ∀ q p, OR (gb sb) (ga sa) (off D sb sa) q p = true →
      (rg (LB D sb) q = 0 ∧ rg (LA D sa) p = 0 ∧ corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 2)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (gb sb q)) ≤ GR a b D sb sa q p) ∨
      corner a b (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 2)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (gb sb q)) + (μ - 1) ≤ GR a b D sb sa q p) :
    tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D := by
  have ea := fun i (hi : i < 3) => dev_one h.ga_lt hX hm2 hi
  have ea' := fun i (hi : i < 3) => dev_neg hX hi
  have eb := fun j (hj : j < 3) => dev_one (gb_lt sb) hY hn2 hj
  have eb' := fun j (hj : j < 3) => dev_neg hY hj
  have h0 : (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) = 0 := by
    have k := sqd_small h.ga_lt (b := a) (by omega)
    rw [hX, Int.mul_zero, Int.mul_zero] at k
    rw [(by omega : sqd (ga sa) a - (3 * a - m) = 0), Int.zero_mul]
  obtain ⟨c, hc, uc⟩ := dev_single (gb_lt sb) hY hn2
  have := h.finish (by omega) (by omega) hX hY (V0 := 0) (δ := μ - 1) (S := 0) (g := 0) hM hI h0 (j := pl c 2) (fun q p r => ?_) (fun q p r => ?_) (fun _ _ _ _ _ _ => by have := slack_nonneg (D := D) hX hY; omega) hC (by omega) (by omega) (by omega)
  · omega
  · have jq := gb_lt sb q
    obtain ⟨k1, k2⟩ := corner_nonneg (a := a) (b := b) (by omega) (by omega) (eb' _ (pl_lt (gb sb q) 1)) (eb _ (pl_lt (gb sb q) 1)) (eb' _ jq) (ea' _ (pl_lt (gb sb q) 1)) (ea' _ (pl_lt (gb sb q) 2)) (ea _ (pl_lt (gb sb q) 2))
    rcases eL q p r with g | g
    · rcases k2 with k2 | k2
      · have e := uc _ (pl_lt _ _) k2
        refine Or.inl ⟨⟨g.1, g.2.1, ?_⟩, by omega⟩
        show gb sb q = (c + 2) % 3
        have : (gb sb q + 1) % 3 = c := e
        omega
      · right; omega
    · right; omega
  · have jq := gb_lt sb q
    obtain ⟨k1, k2⟩ := corner_nonneg (a := a) (b := b) (by omega) (by omega) (eb' _ (pl_lt (gb sb q) 2)) (eb _ (pl_lt (gb sb q) 2)) (eb' _ jq) (ea' _ (pl_lt (gb sb q) 1)) (ea' _ jq) (ea _ jq)
    rcases eR q p r with g | g
    · rcases k2 with k2 | k2
      · have e := uc _ (pl_lt _ _) k2
        refine Or.inl ⟨⟨g.1, g.2.1, ?_⟩, by omega⟩
        show gb sb q = ((c + 2) % 3 + 2) % 3
        have : (gb sb q + 2) % 3 = c := e
        omega
      · right; omega
    · right; omega
end
end BookCrossing.Stable
