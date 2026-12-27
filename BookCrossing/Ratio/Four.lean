import BookCrossing.Ratio.Wider
/-!
# Drawings of `K_{4,n}`

The vertices of the second part have four types. Two vertices of the same type cross once, two vertices of different types do not cross (`Four.exists_drawing`). With suitable multiplicities these are the drawings of `Ratio/Family.lean` for `a = 1`.
-/
namespace BookCrossing.Ratio.Four
open BookCrossing BookCrossing.Check BookCrossing.Num BookCrossing.Blocks BookCrossing.Ratio

/-- the gap of a type -/
def gp (x : Nat) : Nat := [1, 3, 3, 3].getD x 3
/-- the pages of the four edges of a type -/
def pgs (x i : Nat) : Fin 3 := ([[0, 2, 2, 1], [2, 0, 1, 2], [0, 0, 1, 2], [0, 1, 1, 2]].getD x []).getD i 0
def mult (x0 x1 x2 x3 : Nat) : List (Nat × Nat) := [(0, x0), (1, x1), (2, x2), (3, x3)]
def plan (L : List (Nat × Nat)) : Plan 4 where
  c := 4
  gap := gp
  pg := pgs
  W := spread L
theorem cost_val (L : List (Nat × Nat)) : ∀ x, x < 4 → ∀ y, y < 4 → (plan L).cost x y = if x = y then 1 else 0 := by
  show ∀ x, x < 4 → ∀ y, y < 4 → (if x ≤ y then cnt 4 (gp x) (gp y) (fun i => (pgs x i).val) (fun i => (pgs y i).val) else cnt 4 (gp y) (gp x) (fun i => (pgs y i).val) (fun i => (pgs x i).val)) = _
  decide +kernel
theorem plan_length (x0 x1 x2 x3 : Nat) : (plan (mult x0 x1 x2 x3)).W.length = x0 + x1 + x2 + x3 := by
  show (spread _).length = _
  rw [spread_length]
  simp only [mult, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
theorem plan_ok (x0 x1 x2 x3 : Nat) (h : 0 < x0 + x1 + x2 + x3) : (plan (mult x0 x1 x2 x3)).Ok where
  pos := by rw [plan_length]; exact h
  lt x hx := by
    have h := mem_spread hx
    simp only [mult, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    show x < 4
    omega
  mono := (by decide : ∀ y, y < 4 → ∀ x, x < y → gp x ≤ gp y)
/-- **The drawings of `K_{4,n}`** -/
theorem exists_drawing {n : Nat} (x0 x1 x2 x3 : Nat) (hn : n = x0 + x1 + x2 + x3) (h0 : 1 ≤ n) : ∃ D : BookDrawing 4 n 3, crossings D = tri x0 + tri x1 + tri x2 + tri x3 := by
  subst hn
  refine ⟨(plan (mult x0 x1 x2 x3)).drawing (x0 + x1 + x2 + x3), ?_⟩
  have h1 := Plan.crossings_eq (P := plan (mult x0 x1 x2 x3)) (by decide) (plan_ok x0 x1 x2 x3 h0)
  have h2 := dsum_eq_pairs (plan (mult x0 x1 x2 x3)).Co (fun x y => by unfold Plan.Co; rw [Plan.cost_symm]) (plan (mult x0 x1 x2 x3)).W
  rw [← h1, plan_length] at h2
  have e : ∀ x y : Nat, x < 4 → y < 4 → (plan (mult x0 x1 x2 x3)).Co x y = ((if x = y then 1 else 0 : Nat) : Int) := fun x y hx hy => congrArg Int.ofNat (cost_val _ x hx y hy)
  have h3 : dsum (plan (mult x0 x1 x2 x3)).Co (plan (mult x0 x1 x2 x3)).W = dsum (plan (mult x0 x1 x2 x3)).Co (spread (mult x0 x1 x2 x3)) := rfl
  have h4 : lsum (fun a => (plan (mult x0 x1 x2 x3)).Co a a) (plan (mult x0 x1 x2 x3)).W = lsum (fun a => (plan (mult x0 x1 x2 x3)).Co a a) (spread (mult x0 x1 x2 x3)) := rfl
  rw [h3, h4, dsum_spread, lsum_spread] at h2
  generalize crossings ((plan (mult x0 x1 x2 x3)).drawing (x0 + x1 + x2 + x3)) = X at *
  generalize (plan (mult x0 x1 x2 x3)).Co = F at *
  clear h1 h3 h4 h0
  simp only [mult, lsum] at h2
  rw [e 0 0 (by decide) (by decide), e 0 1 (by decide) (by decide), e 0 2 (by decide) (by decide), e 0 3 (by decide) (by decide),
    e 1 0 (by decide) (by decide), e 1 1 (by decide) (by decide), e 1 2 (by decide) (by decide), e 1 3 (by decide) (by decide),
    e 2 0 (by decide) (by decide), e 2 1 (by decide) (by decide), e 2 2 (by decide) (by decide), e 2 3 (by decide) (by decide),
    e 3 0 (by decide) (by decide), e 3 1 (by decide) (by decide), e 3 2 (by decide) (by decide), e 3 3 (by decide) (by decide)] at h2
  have t0 := tri_two x0
  have t1 := tri_two x1
  have t2 := tri_two x2
  have t3 := tri_two x3
  have i0 : 2 * (tri x0 : Int) + x0 = x0 * x0 := by exact_mod_cast t0
  have i1 : 2 * (tri x1 : Int) + x1 = x1 * x1 := by exact_mod_cast t1
  have i2 : 2 * (tri x2 : Int) + x2 = x2 * x2 := by exact_mod_cast t2
  have i3 : 2 * (tri x3 : Int) + x3 = x3 * x3 := by exact_mod_cast t3
  simp at h2
  omega
/-- the crossing number is at most that of the drawings with `Y0 - N`, `Y1 - l`, `k + l` and `N + Y2 - k` vertices of the four types -/
theorem four_le {n c Y0 Y1 Y2 k l : Nat} (h0 : 1 ≤ n) (hn : n = Y0 + Y1 + Y2) (h1 : Y0 ≤ Y1) (h2 : Y0 ≤ Y2) (hk : k ≤ Y2) (hl : l ≤ Y1) (hc : IsBookCrossingNumber 4 n 3 c) :
    (c : Int) ≤ (tri Y0 + tri Y1 + tri Y2) - ((k + l) * Y0 - (k * (k - (Y2 - Y0)) + l * (l - (Y1 - Y0))) - k * l + kap (Y2 - Y0) k) := by
  obtain ⟨N, N1, N2⟩ := kap_eq (Y2 - Y0) k
  obtain ⟨x0, rfl⟩ : ∃ x0, Y0 = x0 + N := ⟨Y0 - N, by omega⟩
  obtain ⟨x1, rfl⟩ : ∃ x1, Y1 = x1 + l := ⟨Y1 - l, by omega⟩
  obtain ⟨x2, rfl⟩ : ∃ x2, Y2 = x2 + k := ⟨Y2 - k, by omega⟩
  obtain ⟨D, hD⟩ := exists_drawing (n := n) x0 x1 (k + l) (N + x2) (by omega) h0
  have h : (c : Int) ≤ crossings D := by exact_mod_cast hc.2 D
  rw [hD] at h
  rw [N2, Int.ofNat_sub h2]
  have t0 := tri_shift x0 N
  have t1 := tri_shift x1 l
  have t2 := tri_shift x2 k
  have t3 := tri_shift k l
  have t4 := tri_shift N x2
  rw [t3, t4] at h
  rw [t0, t1, t2]
  refine Int.le_trans h (Int.le_of_eq ?_)
  push_cast
  grind
end BookCrossing.Ratio.Four

namespace BookCrossing.Ratio
open BookCrossing BookCrossing.Check BookCrossing.Num BookCrossing.Blocks
/-- the sizes of the groups -/
theorem sizes_four {n i : Nat} (hn : 4 ≤ n) (i1 : 1 ≤ i) (i2 : i ≤ 2) : ∃ B j j' Q : Nat, n / 3 - i = B ∧ (n - B + 1) / 2 = B + j ∧ (n - B) / 2 = B + j' ∧ 1 ≤ j ∧ 1 ≤ j' ∧ tri B + tri (B + j') + tri (B + j) = (n - 1) * (n - 2) / 6 + Q := by
  rcases (by omega : n = 4 ∨ n = 5 ∨ 6 ≤ n) with rfl | rfl | h6
  · exact ⟨0, 2, 2, 1, by omega, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 3, 2, 2, by omega, by decide, by decide, by decide, by decide, by decide⟩
  · obtain ⟨b, hb⟩ : ∃ b, b = n / 3 := ⟨_, rfl⟩
    have T := tri_thirds b (n % 3) (by omega) (by omega)
    rw [show 3 * b + n % 3 = n by omega] at T
    rw [T, ← hb]
    have r2 : n % 3 < 3 := Nat.mod_lt _ (by decide)
    obtain ⟨x, hx⟩ : ∃ x, b = x + i := ⟨b - i, by omega⟩
    have t1 := tri_shift x 1
    have t2 := tri_shift x 2
    have t3 := tri_shift x 3
    have t4 := tri_shift x 4
    rw [show tri 1 = 0 from rfl] at t1
    rw [show tri 2 = 1 from rfl] at t2
    rw [show tri 3 = 3 from rfl] at t3
    rw [show tri 4 = 6 from rfl] at t4
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
    · rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with r | r | r
      · exact ⟨x, 2, 1, 1, by omega, by omega, by omega, by decide, by decide, by rw [r, hx]; omega⟩
      · exact ⟨x, 2, 2, 1, by omega, by omega, by omega, by decide, by decide, by rw [r, hx]; omega⟩
      · exact ⟨x, 3, 2, 2, by omega, by omega, by omega, by decide, by decide, by rw [r, hx]; omega⟩
    · rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with r | r | r
      · exact ⟨x, 3, 3, 3, by omega, by omega, by omega, by decide, by decide, by rw [r, hx]; omega⟩
      · exact ⟨x, 4, 3, 4, by omega, by omega, by omega, by decide, by decide, by rw [r, hx]; omega⟩
      · exact ⟨x, 4, 4, 5, by omega, by omega, by omega, by decide, by decide, by rw [r, hx]; omega⟩
/-- the case `m = 4` -/
theorem saving_le_four {n c i : Nat} (hn : 4 ≤ n) (i1 : 1 ≤ i) (i2 : i ≤ 2) (hc : IsBookCrossingNumber 4 n 3 c) (k l : Nat) : c + saving 4 n i k l ≤ ((n - 1) * (n - 2) / 6 : Nat) := by
  obtain ⟨B, j, j', Q, h1, h2, h3, hj, hj', hQ⟩ := sizes_four hn i1 i2
  obtain ⟨l', g1, _, g2⟩ := V_low (a := 1) (B := B) (j := j') (j' := j) (by decide) k l l (by omega)
  rw [V_symm, V_symm 1 B j' j l' k] at g2
  obtain ⟨k', k1, _, k2⟩ := V_low (a := 1) (B := B) (j := j) (j' := j') (by decide) l' k k (by omega)
  rw [saving_eq h1 h2 h3 hj hj' hQ]
  have b1 : ((B + j' : Nat) : Int) = B + j' := by push_cast; rfl
  have b2 : ((B + j : Nat) : Int) = B + j := by push_cast; rfl
  have c1 : B + j - B = j := by omega
  have c2 : B + j' - B = j' := by omega
  have key : (c : Int) ≤ (tri B + tri (B + j') + tri (B + j)) - V 1 B j j' k' l' := by
    unfold V
    rcases (by omega : max (kap j k') (kap j' l') = kap j k' ∨ max (kap j k') (kap j' l') = kap j' l') with m | m
    · have h := Four.four_le (k := k') (l := l') (by omega) (by omega : n = B + (B + j') + (B + j)) (by omega) (by omega) k1 g1 hc
      rw [c1, b1, b2] at h
      rw [m]
      refine Int.le_trans h (Int.le_of_eq ?_)
      push_cast; grind
    · have h := Four.four_le (k := l') (l := k') (by omega) (by omega : n = B + (B + j) + (B + j')) (by omega) (by omega) g1 k1 hc
      rw [c2, b1, b2] at h
      rw [m]
      refine Int.le_trans h (Int.le_of_eq ?_)
      push_cast; grind
  have hQ2 : ((tri B : Int) + tri (B + j') + tri (B + j)) = ((n - 1) * (n - 2) / 6 : Nat) + Q := by exact_mod_cast hQ
  rw [hQ2] at key
  show (c : Int) + (V 1 B j j' k l - Q * (((1 : Nat) : Int) * ((1 : Nat) : Int) + ((1 : Nat) : Int) - 1)) ≤ _
  have e : (Q : Int) * (((1 : Nat) : Int) * ((1 : Nat) : Int) + ((1 : Nat) : Int) - 1) = Q := by simp
  rw [e]
  omega
/-- **The upper bound** for `m ≡ 1 (mod 3)` and all `4 ≤ m ≤ n` -/
theorem saving_upper {m n c i : Nat} (hm : m % 3 = 1) (h4 : 4 ≤ m) (hmn : m ≤ n) (i1 : 1 ≤ i) (i2 : i ≤ 2) (hc : IsBookCrossingNumber m n 3 c) (k l : Nat) :
    c + saving m n i k l ≤ (((m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) : Nat) : Int) := by
  rcases (by omega : m = 4 ∨ 7 ≤ m) with rfl | h7
  · have h := saving_le_four hmn i1 i2 hc k l
    rw [show (4 - 1) * (4 - 2) / 6 = 1 from rfl, Nat.one_mul]; exact h
  · exact saving_le hm h7 hmn i1 i2 hc k l
end BookCrossing.Ratio
