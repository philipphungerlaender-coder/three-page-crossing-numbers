import BookCrossing.Exact.Few
import BookCrossing.Ratio.Defs
/-!
# The main case for `m = 3 a - 2`

Two vertices are missing in the group `A_c`, and there are no wrong edges between opposite groups except at the two corners next to `A_c` (`Main`).
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- All numbers are large compared with the bound `C` for the number of wrong edges between opposite groups. -/
def G0 (C : Int) : Int := 1000000000000000 * ((C + 1) * (C + 1) * ((C + 1) * (C + 1)) * ((C + 1) * (C + 1) * ((C + 1) * (C + 1))))
structure Big (C : Int) (L a b : Nat) : Prop where
  hC : 1 ≤ C
  hL : G0 C ≤ L
  ha : G0 C ≤ a
  hab : a ≤ b
  hba : (b : Int) ≤ C * a

/-- **The main case.** The groups `A_c`, `A_{c+1}`, `A_{c+2}` have `a - 2`, `a`, `a` vertices, and `B_c`, `B_{c+1}`, `B_{c+2}` have `b - μ`, `b - τ`, `b - β` vertices. All wrong edges between opposite groups
belong to the first vertex of `A_{c+2}` and a vertex of `B_{c+1}` (`f = 2`), or to the last vertex of `A_{c+1}` and a vertex of `B_c` (`f = 1`). -/
structure Main {m n : Nat} (C : Int) (L a b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (c : Nat) (μ τ β : Int) : Prop where
  few : Few C L a b D sb sa
  hc : c < 3
  t0 : dev (ga sa) a c = -2
  t1 : dev (ga sa) a (pl c 1) = 0
  t2 : dev (ga sa) a (pl c 2) = 0
  u0 : dev (gb sb) b c = -μ
  u1 : dev (gb sb) b (pl c 1) = -τ
  u2 : dev (gb sb) b (pl c 2) = -β
  hμ : 0 ≤ μ ∧ μ ≤ β
  hτ : 0 ≤ τ ∧ τ ≤ β
  hβ : β ≤ 1
  hO : ∀ q p, OL (gb sb) (ga sa) (off D sb sa) q p = true → gb sb q = pl c 1 ∧ lf (LA D sa) p = 0
  hO' : ∀ q p, OR (gb sb) (ga sa) (off D sb sa) q p = true → gb sb q = c ∧ rg (LA D sa) p = 0
end BookCrossing.Stable
