import BookCrossing.Ratio.Upper
/-!
# The number of crossings of the drawings from `Ratio/Upper.lean`
-/
namespace BookCrossing.Ratio
open BookCrossing BookCrossing.Check BookCrossing.Num BookCrossing.Blocks

theorem tri_add (z e : Nat) : tri (z + e) = tri z + tri e + z * e := by
  have h1 := tri_two z
  have h2 := tri_two e
  have h3 := tri_two (z + e)
  grind
theorem tri_one : tri 1 = 0 := rfl
/-- crossings of two vertices with the same edges -/
def cD (z e : Nat) : Nat := 3 * tri (z + e) + 4 * (z + e) + 1
theorem M_val (z e : Nat) : (M z e 0 0 = cD z e ∧ M z e 0 1 + (tri z + z) = cD z e ∧ M z e 0 2 = 0 ∧ M z e 0 3 = z + e ∧ M z e 0 4 = z + e ∧ M z e 0 5 = 0) ∧
    (M z e 1 2 = 0 ∧ M z e 1 3 = z + e ∧ M z e 1 4 = z + e + tri z ∧ M z e 1 5 = tri z + z) ∧
    (M z e 2 2 = cD z e ∧ M z e 2 3 + (z + e + 1) = cD z e ∧ M z e 2 4 = 0 ∧ M z e 2 5 = 0) ∧ (M z e 3 3 = cD z e ∧ M z e 3 4 = 1 ∧ M z e 3 5 = 0) ∧
    (M z e 4 4 = cD z e ∧ M z e 4 5 + (z + e + 1) = cD z e ∧ M z e 5 5 = cD z e) := by
  have h1 := tri_two z
  have h2 := tri_two e
  simp only [M, sumN, co, cq, va, cD, List.getD_cons_zero, List.getD_cons_succ, tri_one, tri_add, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero, Nat.mul_one, Nat.mul_zero]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> grind

/-! ### The drawings -/
theorem plan_length (z e x0 x2 x3 x4 x5 : Nat) : (plan z e (mult x0 x2 x3 x4 x5)).W.length = x0 + 1 + x2 + x3 + x4 + x5 := by
  show (spread _).length = _
  rw [spread_length]
  simp only [mult, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
theorem plan_ok (z e x0 x2 x3 x4 x5 : Nat) : (plan z e (mult x0 x2 x3 x4 x5)).Ok where
  pos := by rw [plan_length]; omega
  lt x hx := by
    have h := mem_spread hx
    simp only [mult, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    show x < 6
    omega
  mono y hy x hxy := by
    have key : ∀ y, y < 6 → ∀ x, x < y → G x ≤ G y := by decide
    exact off_le (k z e) (key y hy x hxy)
/-- the number of crossings if every type `x` occurs `x_i` times; `C` is the number for two equal vertices -/
theorem crossings_mult (z e x0 x2 x3 x4 x5 : Nat) : 2 * (crossings ((plan z e (mult x0 x2 x3 x4 x5)).drawing (x0 + 1 + x2 + x3 + x4 + x5)) : Int) =
    cD z e * (x0 * x0 - x0 + (x2 * x2 - x2) + (x3 * x3 - x3) + (x4 * x4 - x4) + (x5 * x5 - x5))
      + 2 * (x0 * (cD z e - (tri z + z)) + (z + e) * (x0 * x3) + (z + e) * (x0 * x4) + (z + e) * x3 + (z + e + tri z) * x4 + (tri z + z) * x5
      + (cD z e - (z + e + 1)) * (x2 * x3 + x4 * x5) + x3 * x4) := by
  have h1 := Plan.crossings_eq (P := plan z e (mult x0 x2 x3 x4 x5)) (Nat.succ_pos _) (plan_ok z e x0 x2 x3 x4 x5)
  have h2 := dsum_eq_pairs (plan z e (mult x0 x2 x3 x4 x5)).Co (fun x y => by unfold Plan.Co; rw [Plan.cost_symm]) (plan z e (mult x0 x2 x3 x4 x5)).W
  rw [← h1, plan_length] at h2
  have e1 : ∀ x y : Nat, x < 6 → y < 6 → (plan z e (mult x0 x2 x3 x4 x5)).Co x y = (M z e x y : Int) := fun x y hx hy => congrArg Int.ofNat (cost_M z e _ hx hy)
  have e2 : ∀ x y : Nat, (plan z e (mult x0 x2 x3 x4 x5)).Co x y = (plan z e (mult x0 x2 x3 x4 x5)).Co y x := fun x y => by unfold Plan.Co; rw [Plan.cost_symm]
  have h3 : dsum (plan z e (mult x0 x2 x3 x4 x5)).Co (plan z e (mult x0 x2 x3 x4 x5)).W = dsum (plan z e (mult x0 x2 x3 x4 x5)).Co (spread (mult x0 x2 x3 x4 x5)) := rfl
  have h4 : lsum (fun a => (plan z e (mult x0 x2 x3 x4 x5)).Co a a) (plan z e (mult x0 x2 x3 x4 x5)).W = lsum (fun a => (plan z e (mult x0 x2 x3 x4 x5)).Co a a) (spread (mult x0 x2 x3 x4 x5)) := rfl
  rw [h3, h4, dsum_spread, lsum_spread] at h2
  generalize crossings ((plan z e (mult x0 x2 x3 x4 x5)).drawing (x0 + 1 + x2 + x3 + x4 + x5)) = X at *
  generalize (plan z e (mult x0 x2 x3 x4 x5)).Co = F at *
  clear h1 h3 h4
  simp only [mult, lsum] at h2
  rw [e2 1 0, e2 2 0, e2 2 1, e2 3 0, e2 3 1, e2 3 2, e2 4 0, e2 4 1, e2 4 2, e2 4 3, e2 5 0, e2 5 1, e2 5 2, e2 5 3, e2 5 4,
    e1 0 0 (by decide) (by decide), e1 0 1 (by decide) (by decide), e1 0 2 (by decide) (by decide), e1 0 3 (by decide) (by decide), e1 0 4 (by decide) (by decide), e1 0 5 (by decide) (by decide),
    e1 1 1 (by decide) (by decide), e1 1 2 (by decide) (by decide), e1 1 3 (by decide) (by decide), e1 1 4 (by decide) (by decide), e1 1 5 (by decide) (by decide),
    e1 2 2 (by decide) (by decide), e1 2 3 (by decide) (by decide), e1 2 4 (by decide) (by decide), e1 2 5 (by decide) (by decide),
    e1 3 3 (by decide) (by decide), e1 3 4 (by decide) (by decide), e1 3 5 (by decide) (by decide),
    e1 4 4 (by decide) (by decide), e1 4 5 (by decide) (by decide), e1 5 5 (by decide) (by decide)] at h2
  obtain ⟨⟨m00, m01, m02, m03, m04, m05⟩, ⟨m12, m13, m14, m15⟩, ⟨m22, m23, m24, m25⟩, ⟨m33, m34, m35⟩, m44, m45, m55⟩ := M_val z e
  rw [m00, m02, m03, m04, m05, m12, m13, m14, m15, m22, m24, m25, m33, m34, m35, m44, m55] at h2
  have m01' : (M z e 0 1 : Int) = cD z e - (tri z + z) := by omega
  have m23' : (M z e 2 3 : Int) = cD z e - (z + e + 1) := by omega
  have m45' : (M z e 4 5 : Int) = cD z e - (z + e + 1) := by omega
  rw [m01', m23', m45'] at h2
  generalize (M z e 1 1 : Int) = y at *
  clear m00 m01 m02 m03 m04 m05 m12 m13 m14 m15 m22 m23 m24 m25 m33 m34 m35 m44 m45 m55 m01' m23' m45' e1 e2
  push_cast at h2 ⊢
  generalize (cD z e : Int) = c at *
  generalize (tri z : Int) = t at *
  grind

/-- the drawing for `m = 3 a + 1` and parts of the second part with `A`, `A + tx` and `A + ty` vertices -/
theorem exists_drawing (a A tx ty k l z : Nat) (hz : z + 1 ≤ a) (hA : 1 ≤ A) (hk : k ≤ A + tx) (hl : l ≤ A + ty) (hx : tx ≤ 1) (hy : ty ≤ 1) :
    ∃ D : BookDrawing (3 * a + 1) (3 * A + tx + ty) 3, (crossings D : Int) =
      (3 * tri a + a) * (3 * tri A + (tx + ty) * A) - (A * (k + l) - a * (k * k - tx * k + l * l - ty * l) - k * l + (k * z - (1 + tx) * (tri z + z))) := by
  obtain ⟨e, rfl⟩ : ∃ e, a = z + e + 1 := ⟨a - (z + 1), by omega⟩
  obtain ⟨x0, rfl⟩ : ∃ x0, A = x0 + 1 := ⟨A - 1, by omega⟩
  obtain ⟨x2, h2⟩ : ∃ x2, x2 + l = x0 + 1 + ty := ⟨x0 + 1 + ty - l, by omega⟩
  obtain ⟨x5, h5⟩ : ∃ x5, x5 + k = x0 + 1 + tx := ⟨x0 + 1 + tx - k, by omega⟩
  have hm : 3 * (z + e) + 4 = 3 * (z + e + 1) + 1 := by omega
  have hn : x0 + 1 + x2 + l + k + x5 = 3 * (x0 + 1) + tx + ty := by omega
  have key := crossings_mult z e x0 x2 l k x5
  rw [← hm, ← hn]
  refine ⟨(plan z e (mult x0 x2 l k x5)).drawing (x0 + 1 + x2 + l + k + x5), ?_⟩
  generalize crossings ((plan z e (mult x0 x2 l k x5)).drawing (x0 + 1 + x2 + l + k + x5)) = X at *
  have c1 : tri (z + e + 1) = tri (z + e) + (z + e) := rfl
  have c2 : tri (x0 + 1) = tri x0 + x0 := rfl
  have t0 := tri_two x0
  have tz := tri_two z
  have hc : cD z e = 3 * tri (z + e + 1) + (z + e + 1) := by unfold cD; omega
  rw [hc] at key
  have x2' : (x2 : Int) = x0 + 1 + ty - l := by omega
  have x5' : (x5 : Int) = x0 + 1 + tx - k := by omega
  rw [x2', x5'] at key
  have t0' : 2 * (tri x0 : Int) = x0 * x0 - x0 := by have : 2 * (tri x0 : Int) + x0 = x0 * x0 := by exact_mod_cast t0
                                                     omega
  clear hm hn h2 h5 x2' x5' hc c1 t0 tz hz hA hk hl
  rw [c2]
  push_cast at key ⊢
  generalize (tri (z + e + 1) : Int) = t at *
  generalize (tri z : Int) = s at *
  generalize (tri x0 : Int) = r at *
  have g : ∀ u v : Int, 2 * u = 2 * v → u = v := by intros; omega
  apply g
  rw [key]
  have e1 : ∀ c w q : Int, 2 * (c * (3 * (r + x0) + w) - q) = c * (3 * (2 * r + 2 * x0) + 2 * w) - 2 * q := by intros; grind
  rw [e1, t0']
  clear key t0' g e1
  rcases (by omega : tx = 0 ∨ tx = 1) with rfl | rfl <;> rcases (by omega : ty = 0 ∨ ty = 1) with rfl | rfl <;> grind
end BookCrossing.Ratio
