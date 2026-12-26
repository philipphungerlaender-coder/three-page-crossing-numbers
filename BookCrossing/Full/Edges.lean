import BookCrossing.Full.Combine
import BookCrossing.Any.Final
/-!
# The three classes of wrong edges in a drawing close to the normal drawing
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem rot3 (F : Nat → Int) {j : Nat} (hj : j < 3) : F j + F (pl j 1) + F (pl j 2) = F 0 + F 1 + F 2 := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · rfl
  · show F 1 + F 2 + F 0 = _; omega
  · show F 2 + F 0 + F 1 = _; omega
/-- at most one group is too small by `3 b - n` if no group is too large -/
theorem special_index {n : Nat} {J : Fin n → Nat} (hJ : ∀ w, J w < 3) (b : Nat) :
    ∃ js, js < 3 ∧ ∀ i, i < 3 → dev J b i = -(3 * b - n) → 1 ≤ (3 * b - n : Int) → excess J b = 0 → i = js := by
  have s := dev_sum hJ b
  have p0 := pos_nonneg (dev J b 0)
  have p1 := pos_nonneg (dev J b 1)
  have p2 := pos_nonneg (dev J b 2)
  have q0 := le_pos (dev J b 0)
  have q1 := le_pos (dev J b 1)
  have q2 := le_pos (dev J b 2)
  by_cases g : ∃ i, i < 3 ∧ dev J b i = -(3 * b - n) ∧ 1 ≤ (3 * b - n : Int) ∧ excess J b = 0
  · obtain ⟨i, hi, h1, h2, h3⟩ := g
    refine ⟨i, hi, fun k hk g1 _ _ => ?_⟩
    unfold excess at h3
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> first | rfl | (exfalso; omega)
  · exact ⟨0, by decide, fun i hi h1 h2 h3 => absurd ⟨i, hi, h1, h2, h3⟩ g⟩

theorem pl_12 {j : Nat} (hj : j < 3) : pl (pl j 1) 1 = pl j 2 ∧ pl (pl j 1) 2 = j ∧ pl (pl j 2) 1 = j ∧ pl (pl j 2) 2 = pl j 1 := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> decide

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- the loss for one edge because of groups of a wrong size -/
def lossFull (a b : Nat) (sb : Fin n → Nat) (sa : Fin m → Nat) : Int := 20 * (a * excess (gb sb) b + b * excess (ga sa) a)

theorem NearAny.class_L (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (ha : 1000 ≤ a) (hb : 1000 ≤ b)
    (hd : ((3 * a - m : Int) = 0 ∨ (3 * a - m : Int) = 1) ∧ ((3 * b - n : Int) = 0 ∨ (3 * b - n : Int) = 1) ∨ (3 * a - m : Int) = 0 ∧ (3 * b - n : Int) = 2 ∧ (a : Int) + 1 ≤ b)
    {js : Nat} (hjs : ∀ i, i < 3 → dev (gb sb) b i = -(3 * b - n) → 1 ≤ (3 * b - n : Int) → excess (gb sb) b = 0 → i = js)
    (q : Fin n) (p : Fin m) (r : OL (gb sb) (ga sa) (off D sb sa) q p = true) :
    ((lf (LB D sb) q = 0 ∧ lf (LA D sa) p = 0 ∧ gb sb q = pl js 2) ∧ 0 ≤ VL a b D sb sa q p) ∨
      a * (lf (LB D sb) q + 1) - lossFull a b sb sa ≤ VL a b D sb sa q p ∨ b * (lf (LA D sa) p + 1) - lossFull a b sb sa ≤ VL a b D sb sa q p := by
  have jq := gb_lt sb q
  have x := h.up_a hL
  have y := h.up_b hL
  have s1 := (ord_b (D := D) h.rb).size q
  have s2 := (ord_a (D := D) h.ra).size p
  have ip : ga sa p = pl (gb sb q) 1 := ol_iff r
  have pp := pl_12 jq
  have X1 := h.xr_le hL (by omega) q
  have Y1 := h.yr_le hL (by omega) p
  have key := edge_class (a := a) (b := b) (l := lf (LB D sb) q) (r := rg (LB D sb) q) (l' := lf (LA D sa) p) (r' := rg (LA D sa) p)
    (h0 := dev (gb sb) b (gb sb q)) (h1 := dev (gb sb) b (pl (gb sb q) 1)) (h2 := dev (gb sb) b (pl (gb sb q) 2))
    (e0 := dev (ga sa) a (gb sb q)) (e1 := dev (ga sa) a (pl (gb sb q) 1)) (e2 := dev (ga sa) a (pl (gb sb q) 2)) (d := 3 * a - m) (d' := 3 * b - n) (x := excess (ga sa) a) (y := excess (gb sb) b)
    (by omega) (by omega) (lf_nonneg q) (lf_nonneg p) (by unfold dev; omega) (by rw [← ip]; unfold dev; omega) X1 Y1
    (by rw [rot3 (dev (ga sa) a) jq, dev_sum h.ga_lt a]; omega) (by rw [rot3 (dev (gb sb) b) jq, dev_sum (gb_lt sb) b]; omega)
    (rot3 (fun i => pos (dev (ga sa) a i)) jq).symm (rot3 (fun i => pos (dev (gb sb) b i)) jq).symm x.2 y.2 hd
  have e : VL a b D sb sa q p = valn a b (lf (LB D sb) q) (rg (LB D sb) q) (lf (LA D sa) p) (rg (LA D sa) p) (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 1)) (dev (gb sb) b (pl (gb sb q) 2))
      (dev (ga sa) a (gb sb q)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 2))
      (su fun w => bi (LB D sb w q) * xr (gb sb) (ga sa) (off D sb sa) w) (su fun t => bi (LA D sa t p) * yr (gb sb) (ga sa) (off D sb sa) t) := by
    unfold VL edgeVal valn HL
    dsimp only
    rw [ip, pp.1, pp.2.1]
    unfold dev
    simp only [add_sub_self]
  rw [e]
  refine key.imp (fun k => ⟨⟨k.1, k.2.1, ?_⟩, k.2.2.1⟩) (fun k => k)
  have := hjs _ (pl_lt _ _) k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2
  rw [← this, pp.2.1]

theorem NearAny.class_R (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (ha : 1000 ≤ a) (hb : 1000 ≤ b)
    (hd : ((3 * a - m : Int) = 0 ∨ (3 * a - m : Int) = 1) ∧ ((3 * b - n : Int) = 0 ∨ (3 * b - n : Int) = 1) ∨ (3 * a - m : Int) = 0 ∧ (3 * b - n : Int) = 2 ∧ (a : Int) + 1 ≤ b)
    {js : Nat} (hjs : ∀ i, i < 3 → dev (gb sb) b i = -(3 * b - n) → 1 ≤ (3 * b - n : Int) → excess (gb sb) b = 0 → i = js)
    (q : Fin n) (p : Fin m) (r : OR (gb sb) (ga sa) (off D sb sa) q p = true) :
    ((rg (LB D sb) q = 0 ∧ rg (LA D sa) p = 0 ∧ gb sb q = pl js 1) ∧ 0 ≤ VR a b D sb sa q p) ∨
      a * (rg (LB D sb) q + 1) - lossFull a b sb sa ≤ VR a b D sb sa q p ∨ b * (rg (LA D sa) p + 1) - lossFull a b sb sa ≤ VR a b D sb sa q p := by
  have jq := gb_lt sb q
  have x := h.up_a hL
  have y := h.up_b hL
  have s1 := (ord_b (D := D) h.rb).size q
  have s2 := (ord_a (D := D) h.ra).size p
  have ip : ga sa p = pl (gb sb q) 1 := or_iff r
  have pp := pl_12 jq
  have X1 := h.xl_le hL (by omega) q
  have Y1 := h.yl_le hL (by omega) p
  have key := edge_class (a := a) (b := b) (l := rg (LB D sb) q) (r := lf (LB D sb) q) (l' := rg (LA D sa) p) (r' := lf (LA D sa) p)
    (h0 := dev (gb sb) b (gb sb q)) (h1 := dev (gb sb) b (pl (gb sb q) 2)) (h2 := dev (gb sb) b (pl (gb sb q) 1))
    (e0 := dev (ga sa) a (pl (gb sb q) 2)) (e1 := dev (ga sa) a (pl (gb sb q) 1)) (e2 := dev (ga sa) a (gb sb q)) (d := 3 * a - m) (d' := 3 * b - n) (x := excess (ga sa) a) (y := excess (gb sb) b)
    (by omega) (by omega) (rg_nonneg q) (rg_nonneg p) (by unfold dev; omega) (by rw [← ip]; unfold dev; omega) X1 Y1
    (by have := rot3 (dev (ga sa) a) jq; have := dev_sum h.ga_lt a; omega) (by have := rot3 (dev (gb sb) b) jq; have := dev_sum (gb_lt sb) b; omega)
    (by have : _ = excess (ga sa) a := rot3 (fun i => pos (dev (ga sa) a i)) jq; omega) (by have : _ = excess (gb sb) b := rot3 (fun i => pos (dev (gb sb) b i)) jq; omega) x.2 y.2 hd
  have e : VR a b D sb sa q p = valn a b (rg (LB D sb) q) (lf (LB D sb) q) (rg (LA D sa) p) (lf (LA D sa) p) (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 2)) (dev (gb sb) b (pl (gb sb q) 1))
      (dev (ga sa) a (pl (gb sb q) 2)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (gb sb q))
      (su fun w => bi (LB D sb q w) * xl (gb sb) (ga sa) (off D sb sa) w) (su fun t => bi (LA D sa p t) * yl (gb sb) (ga sa) (off D sb sa) t) := by
    unfold VR edgeVal valn HR
    dsimp only
    rw [ip, pp.2.1]
    unfold dev
    simp only [add_sub_self]
    rfl
  rw [e]
  refine key.imp (fun k => ⟨⟨k.1, k.2.1, ?_⟩, k.2.2.1⟩) (fun k => k)
  have := hjs _ (pl_lt _ _) k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2
  rw [← this, pp.2.2.1]
end
end BookCrossing.Stable
