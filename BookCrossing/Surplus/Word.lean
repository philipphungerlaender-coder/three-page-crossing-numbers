import BookCrossing.Few.Letters
import BookCrossing.Surplus.Raw
import BookCrossing.Surplus.Order
/-!
# The words of two vertices in terms of the wrong edges to the neighbouring groups
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- the cost of a word whose letters occur `x`, `y` and `z` times too often -/
def wt3 (x y z : Int) : Int := 2 * (x * (x + 1)) + 2 * (y * (y + 1)) + 2 * (z * (z + 1))
theorem small_letter {x : Int} (h : 2 * (x * (x + 1)) < 4) : x = 0 ∨ x = -1 := by
  rcases (by omega : (x = 0 ∨ x = -1) ∨ 1 ≤ x ∨ x ≤ -2) with g | g | g
  · exact g
  · exfalso
    have := Int.mul_le_mul g (by omega : 2 ≤ x + 1) (by decide) (by omega); omega
  · exfalso
    have := Int.mul_le_mul (by omega : 2 ≤ -x) (by omega : 1 ≤ -(x + 1)) (by decide) (by omega); grind
/-- a word costs nothing or at least 4 -/
theorem wt3_zero {x y z : Int} (h : wt3 x y z < 4) : (x = 0 ∨ x = -1) ∧ (y = 0 ∨ y = -1) ∧ (z = 0 ∨ z = -1) := by
  have h0 := mul_succ_nonneg x
  have h1 := mul_succ_nonneg y
  have h2 := mul_succ_nonneg z
  unfold wt3 at h
  exact ⟨small_letter (by omega), small_letter (by omega), small_letter (by omega)⟩
/-- a pair of vertices of `B_{c+1}`: both have a wrong edge to the opposite group -/
theorem word_two (r r' l l' : Int) : 4 * (l - l' + (2 * r + r' - 1)) ≤ wt3 (0 - (r + r') + l') (0 + r + l) (-2 - (l' + l) + r') := by
  have h1 := mul_succ_nonneg (0 - (r + r') + l' + 1)
  have h2 := mul_succ_nonneg (r + l - 1)
  have h3 := mul_succ_nonneg (-2 - (l' + l) + r')
  unfold wt3; grind
/-- a pair of vertices of `B_{c+1}`: only the first one has a wrong edge to the opposite group -/
theorem word_one {r : Int} (r' l l' : Int) (hr : 0 ≤ r) : 4 * l ≤ wt3 (0 - (r + r') + l') (0 + r + l) (-2 - (l' + l) + r') := by
  have h1 := mul_succ_nonneg (0 - (r + r') + l')
  have h2 := mul_succ_nonneg (r + l - 1)
  have h3 := mul_succ_nonneg (-2 - (l' + l) + r')
  unfold wt3; grind
theorem word_cell (r r' : Int) : wt3 (0 - (r + r') + 0) (-2 + r + 1) (0 - (0 + 1) + r') = (r * r + r * r' + r' * r' - r - r') * 4 := by unfold wt3; grind

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
theorem Close.XB_eq (h : Close L a b D sb sa) {v w : Fin n} (r : LB D sb v w = true) : XB D sb sa a v w =
    wt3 (dev (ga sa) a (gb sb v) - (rho (gb sb) (ga sa) (off D sb sa) v + rho' (gb sb) (ga sa) (off D sb sa) v) + lam' (gb sb) (ga sa) (off D sb sa) w)
      (dev (ga sa) a (pl (gb sb v) 1) + rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w)
      (dev (ga sa) a (pl (gb sb v) 2) - (lam' (gb sb) (ga sa) (off D sb sa) w + lam (gb sb) (ga sa) (off D sb sa) w) + rho' (gb sb) (ga sa) (off D sb sa) v) := by
  obtain ⟨g0, g1, g2⟩ := letters_b (sb := sb) h.ga_lt (ord_b (D := D) h.rb) r
  have xe := xr_eq (off_lt D sb sa) (J := gb sb) (I := ga sa) v
  have ye := xl_eq (off_lt D sb sa) (J := gb sb) (I := ga sa) w
  unfold XB W3 wt3 dev
  rw [show gs (WB D sb sa v w) 0 - (a : Int) = gs (ga sa) (gb sb v) - a - (rho (gb sb) (ga sa) (off D sb sa) v + rho' (gb sb) (ga sa) (off D sb sa) v) + lam' (gb sb) (ga sa) (off D sb sa) w by omega,
    show gs (WB D sb sa v w) 1 - (a : Int) = gs (ga sa) (pl (gb sb v) 1) - a + rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w by omega,
    show gs (WB D sb sa v w) 2 - (a : Int) = gs (ga sa) (pl (gb sb v) 2) - a - (lam' (gb sb) (ga sa) (off D sb sa) w + lam (gb sb) (ga sa) (off D sb sa) w) + rho' (gb sb) (ga sa) (off D sb sa) v by omega]
theorem Close.XA_eq (h : Close L a b D sb sa) {s t : Fin m} (r : LA D sa s t = true) : XA D sb sa b s t =
    wt3 (dev (gb sb) b (ga sa s) - (sig' (gb sb) (ga sa) (off D sb sa) t + sig (gb sb) (ga sa) (off D sb sa) t) + mu' (gb sb) (ga sa) (off D sb sa) s)
      (dev (gb sb) b (pl (ga sa s) 1) - (mu (gb sb) (ga sa) (off D sb sa) s + mu' (gb sb) (ga sa) (off D sb sa) s) + sig' (gb sb) (ga sa) (off D sb sa) t)
      (dev (gb sb) b (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t) := by
  obtain ⟨g0, g1, g2⟩ := letters_a (sb := sb) h.ga_lt (ord_a (D := D) h.ra) r
  have xe := yr_eq (off_lt D sb sa) (J := gb sb) (I := ga sa) s
  have ye := yl_eq (off_lt D sb sa) (J := gb sb) (I := ga sa) t
  unfold XA W3 wt3 dev
  rw [show gs (WA D sb sa s t) 0 - (b : Int) = gs (gb sb) (ga sa s) - b - (sig' (gb sb) (ga sa) (off D sb sa) t + sig (gb sb) (ga sa) (off D sb sa) t) + mu' (gb sb) (ga sa) (off D sb sa) s by omega,
    show gs (WA D sb sa s t) 1 - (b : Int) = gs (gb sb) (pl (ga sa s) 1) - b - (mu (gb sb) (ga sa) (off D sb sa) s + mu' (gb sb) (ga sa) (off D sb sa) s) + sig' (gb sb) (ga sa) (off D sb sa) t by omega,
    show gs (WA D sb sa s t) 2 - (b : Int) = gs (gb sb) (pl (ga sa s) 2) - b + mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t by omega]
theorem XB_nonneg (v w : Fin n) : 0 ≤ XB D sb sa a v w := W3_nonneg _ _
theorem XA_nonneg (s t : Fin m) : 0 ≤ XA D sb sa b s t := W3_nonneg _ _
end
end BookCrossing.Stable
