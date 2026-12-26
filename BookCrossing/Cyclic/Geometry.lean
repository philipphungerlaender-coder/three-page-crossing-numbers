import BookCrossing.Check.Types
/-! Positions of the a-vertices counted from the gap of a b-vertex. The number of crossings of two b-vertices then depends only on the distance of their gaps and on their two page functions. -/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (K sumN cnt sumN_comm sumN_congr sumN_le sumN_const)

/-- crossing predicate for two vertices whose gaps have distance `d`; `i` and `j` are counted from the gap of the respective vertex -/
def X (m d i j : Nat) : Bool := K 0 d i ((d + j) % m)
/-- crossings of two such vertices, the first one before the second one if `d = 0` -/
def crel (m d : Nat) (f f' : Nat → Nat) : Nat := sumN m fun i => sumN m fun j => bif (f i == f' j) && X m d i j then 1 else 0

theorem sumN_append (a : Nat) (F : Nat → Nat) : ∀ b, sumN (a + b) F = sumN a F + sumN b fun i => F (a + i)
  | 0 => rfl
  | b + 1 => by
    show sumN (a + b) F + F (a + b) = sumN a F + (sumN b (fun i => F (a + i)) + F (a + b))
    rw [sumN_append a F b]; omega

/-- a sum over all a-vertices can start at any of them -/
theorem sumN_rot {m g : Nat} (hg : g < m) (G : Nat → Nat) : sumN m (fun i => G ((g + i) % m)) = sumN m G := by
  have h1 := sumN_append (m - g) (fun i => G ((g + i) % m)) g
  rw [Nat.sub_add_cancel (Nat.le_of_lt hg)] at h1
  have h2 := sumN_append g G (m - g)
  rw [Nat.add_sub_cancel' (Nat.le_of_lt hg)] at h2
  have h3 : sumN (m - g) (fun i => G ((g + i) % m)) = sumN (m - g) fun i => G (g + i) := by
    apply sumN_congr; intro i hi
    rw [Nat.mod_eq_of_lt (by omega)]
  have h4 : sumN g (fun i => G ((g + (m - g + i)) % m)) = sumN g G := by
    apply sumN_congr; intro i hi
    have e : g + (m - g + i) = m + i := by omega
    rw [e, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2, h3, h4]; omega

theorem cnt_rel {m g h d : Nat} (hg : g < m) (hh : h < m) (hK : ∀ i, i < m → ∀ j, j < m → K g h ((g + i) % m) ((h + j) % m) = X m d i j) (f f' : Nat → Nat) :
    cnt m g h f f' = crel m d (fun i => f ((g + i) % m)) (fun j => f' ((h + j) % m)) := by
  unfold cnt crel
  rw [← sumN_rot hg fun i => sumN m fun j => bif (f i == f' j) && K g h i j then 1 else 0]
  apply sumN_congr; intro i hi
  rw [← sumN_rot hh fun j => bif (f ((g + i) % m) == f' j) && K g h ((g + i) % m) j then 1 else 0]
  apply sumN_congr; intro j hj
  rw [hK i hi j hj]
theorem cnt_rel' {m g h d : Nat} (hg : g < m) (hh : h < m) (hK : ∀ i, i < m → ∀ j, j < m → K h g ((h + j) % m) ((g + i) % m) = X m d i j) (f f' : Nat → Nat) :
    cnt m h g f' f = crel m d (fun i => f ((g + i) % m)) (fun j => f' ((h + j) % m)) := by
  unfold cnt crel
  rw [sumN_comm, ← sumN_rot hg fun j => sumN m fun i => bif (f' i == f j) && K h g i j then 1 else 0]
  apply sumN_congr; intro i hi
  rw [← sumN_rot hh fun j => bif (f' j == f ((g + i) % m)) && K h g j ((g + i) % m) then 1 else 0]
  apply sumN_congr; intro j hj
  rw [hK i hi j hj, show (f' ((h + j) % m) == f ((g + i) % m)) = (f ((g + i) % m) == f' ((h + j) % m)) from BEq.comm]

/-- the finitely many facts about the crossing predicate that are needed for a given `m` -/
def Geo (m : Nat) : Prop := ∀ g, g < m → ∀ h, h < m → ∀ i, i < m → ∀ j, j < m →
  (if g ≤ h then K g h ((g + i) % m) ((h + j) % m) = X m (h - g) i j else K h g ((h + j) % m) ((g + i) % m) = X m (h + m - g) i j)
instance (m : Nat) : Decidable (Geo m) := by unfold Geo; infer_instance

variable {m : Nat}
/-- page function counted from the own gap -/
def rel (x : Ty m) : Nat → Nat := fun i => x.fn ((x.g.val + i) % m)
theorem rel_lt (x : Ty m) (i : Nat) (hi : i < m) : rel x i < 3 := x.fn_lt _ (Nat.mod_lt _ (by omega))
/-- distance from the gap of `x` to the gap of `y` -/
def dist (x y : Ty m) : Nat := if x.g.val ≤ y.g.val then y.g.val - x.g.val else y.g.val + m - x.g.val
theorem dist_lt (x y : Ty m) : dist x y < m := by
  have h1 := x.g.isLt; have h2 := y.g.isLt
  unfold dist; split <;> omega
theorem dist_symm (x y : Ty m) (h : dist x y ≠ 0) : dist y x = m - dist x y := by
  have h1 := x.g.isLt; have h2 := y.g.isLt
  unfold dist at *
  by_cases c : x.g.val ≤ y.g.val
  · rw [ite_eq_left c] at h ⊢
    rw [ite_eq_right (by omega)]; omega
  · rw [ite_eq_right c] at h ⊢
    rw [ite_eq_left (by omega)]; omega
theorem dist_symm0 (x y : Ty m) (h : dist x y = 0) : dist y x = 0 := by
  have h1 := x.g.isLt; have h2 := y.g.isLt
  unfold dist at *
  by_cases c : x.g.val ≤ y.g.val
  · rw [ite_eq_left c] at h
    by_cases c' : y.g.val ≤ x.g.val
    · rw [ite_eq_left c']; omega
    · omega
  · rw [ite_eq_right c] at h; omega

theorem co_rel (hG : Geo m) (x y : Ty m) (h : dist x y ≠ 0) : Ty.co x y = crel m (dist x y) (rel x) (rel y) := by
  have hx := x.g.isLt; have hy := y.g.isLt
  unfold Ty.co
  rcases Nat.lt_trichotomy x.g.val y.g.val with c | c | c
  · rw [ite_eq_left c]
    have e : dist x y = y.g.val - x.g.val := by unfold dist; rw [ite_eq_left (Nat.le_of_lt c)]
    rw [e]
    refine cnt_rel hx hy (fun i hi j hj => ?_) x.fn y.fn
    have := hG _ hx _ hy i hi j hj
    rw [ite_eq_left (Nat.le_of_lt c)] at this; exact this
  · exfalso; apply h; unfold dist; rw [ite_eq_left (by omega)]; omega
  · rw [ite_eq_right (by omega), ite_eq_left c]
    have e : dist x y = y.g.val + m - x.g.val := by unfold dist; rw [ite_eq_right (by omega)]
    rw [e]
    refine cnt_rel' hx hy (fun i hi j hj => ?_) x.fn y.fn
    have := hG _ hx _ hy i hi j hj
    rw [ite_eq_right (by omega)] at this; exact this
theorem co_rel0 (hG : Geo m) (x y : Ty m) (h : dist x y = 0) : Ty.co x y = min (crel m 0 (rel x) (rel y)) (crel m 0 (rel y) (rel x)) := by
  have hx := x.g.isLt; have hy := y.g.isLt
  have e : x.g.val = y.g.val := by
    unfold dist at h
    by_cases c : x.g.val ≤ y.g.val
    · rw [ite_eq_left c] at h; omega
    · rw [ite_eq_right c] at h; omega
  have key : ∀ f f' : Nat → Nat, cnt m x.g x.g f f' = crel m 0 (fun i => f ((x.g.val + i) % m)) (fun j => f' ((x.g.val + j) % m)) := by
    intro f f'
    refine cnt_rel hx hx (fun i hi j hj => ?_) f f'
    have := hG _ hx _ hx i hi j hj
    rw [ite_eq_left (Nat.le_refl _), Nat.sub_self] at this; exact this
  unfold Ty.co
  rw [ite_eq_right (by omega), ite_eq_right (by omega), key, key]
  unfold rel
  rw [← e]

/-- An inequality for all distances up to `m / 2` extends to all pairs of types, if the form is symmetric. -/
theorem ext_dist (hG : Geo m) (lam M : Int) (P : Ty m → Ty m → Int) (hP : ∀ x y, P x y = P y x)
    (H : ∀ x y : Ty m, 2 * dist x y ≤ m → lam + P x y ≤ M * (crel m (dist x y) (rel x) (rel y) : Int)) (x y : Ty m) : lam + P x y ≤ M * (Ty.co x y : Int) := by
  by_cases h0 : dist x y = 0
  · have h1 := H x y (by omega)
    have h2 := H y x (by rw [dist_symm0 x y h0]; omega)
    rw [dist_symm0 x y h0, hP y x] at h2
    rw [h0] at h1
    rw [co_rel0 hG x y h0]
    rcases Nat.le_total (crel m 0 (rel x) (rel y)) (crel m 0 (rel y) (rel x)) with h3 | h3
    · rw [Nat.min_eq_left h3]; exact h1
    · rw [Nat.min_eq_right h3]; exact h2
  · by_cases h1 : 2 * dist x y ≤ m
    · rw [co_rel hG x y h0]; exact H x y h1
    · have h2 := dist_symm x y h0
      have h3 := dist_lt x y
      have h4 : dist y x ≠ 0 := by omega
      rw [Ty.co_symm, co_rel hG y x h4, hP x y]
      exact H y x (by omega)

theorem crel_le (m d : Nat) (f f' : Nat → Nat) : crel m d f f' ≤ m * m := by
  unfold crel
  rw [← sumN_const m m]
  apply sumN_le; intro i _
  have : sumN m (fun j => bif (f i == f' j) && X m d i j then 1 else 0) ≤ sumN m fun _ => 1 := by
    apply sumN_le; intro j _
    cases (f i == f' j) && X m d i j <;> decide
  rw [sumN_const, Nat.mul_one] at this; exact this
end BookCrossing.Cyclic
