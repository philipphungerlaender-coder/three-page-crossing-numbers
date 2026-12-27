import BookCrossing.Quad.Local
/-!
# The sizes of the groups

`a` is a third of the number `m` of vertices, rounded up, so `m = 3 a - d` with `d = 0, 1, 2`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem add_sub_self (x y : Int) : x + (y - x) = y := by omega
theorem sq_le {x y : Int} (h : -y ≤ x ∧ x ≤ y) : x * x ≤ y * y := by
  have h1 : 0 ≤ (y - x) * (y + x) := Int.mul_nonneg (by omega) (by omega)
  grind
/-- a product of two neighbouring integers is not negative -/
theorem mul_succ_nonneg (z : Int) : 0 ≤ z * (z + 1) := by
  rcases (by omega : 0 ≤ z ∨ z ≤ -1) with h | h
  · exact Int.mul_nonneg h (by omega)
  · have := Int.mul_nonneg (by omega : 0 ≤ -z) (by omega : 0 ≤ -(z + 1)); grind

/-! ## Positive parts -/
/-- positive part -/
def pos (x : Int) : Int := if 0 ≤ x then x else 0
theorem pos_nonneg (x : Int) : 0 ≤ pos x := by unfold pos; split <;> omega
theorem le_pos (x : Int) : x ≤ pos x := by unfold pos; split <;> omega
theorem pos_of_nonneg {x : Int} (h : 0 ≤ x) : pos x = x := ite_eq_left h
theorem pos_of_neg {x : Int} (h : x ≤ 0) : pos x = 0 := by unfold pos; split <;> omega
theorem pos_neg (x : Int) : pos (-x) = pos x - x := by unfold pos; split <;> split <;> omega

/-! ## The three groups -/
theorem pl_lt (x d : Nat) : pl x d < 3 := Nat.mod_lt _ (by decide)
theorem pl_12 {j : Nat} (hj : j < 3) : pl (pl j 1) 1 = pl j 2 ∧ pl (pl j 1) 2 = j ∧ pl (pl j 2) 1 = j ∧ pl (pl j 2) 2 = pl j 1 := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> decide
theorem rot3 (F : Nat → Int) {j : Nat} (hj : j < 3) : F j + F (pl j 1) + F (pl j 2) = F 0 + F 1 + F 2 := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · rfl
  · show F 1 + F 2 + F 0 = _; omega
  · show F 2 + F 0 + F 1 = _; omega

/-! ## Groups that are too large or too small -/
/-- size of a group minus `b` -/
def dev {n : Nat} (J : Fin n → Nat) (b j : Nat) : Int := gs J j - b
/-- the sum of the positive parts -/
def excess {n : Nat} (J : Fin n → Nat) (b : Nat) : Int := pos (dev J b 0) + pos (dev J b 1) + pos (dev J b 2)
theorem dev_sum {n : Nat} {J : Fin n → Nat} (hJ : ∀ w, J w < 3) (b : Nat) : dev J b 0 + dev J b 1 + dev J b 2 = n - 3 * b := by
  have := size_sum hJ; unfold dev; omega
theorem excess_nonneg {n : Nat} (J : Fin n → Nat) (b : Nat) : 0 ≤ excess J b := by
  have h1 := pos_nonneg (dev J b 0)
  have h2 := pos_nonneg (dev J b 1)
  have h3 := pos_nonneg (dev J b 2)
  unfold excess; omega
theorem dev_le {n : Nat} {J : Fin n → Nat} (hJ : ∀ w, J w < 3) {b : Nat} (_ : n ≤ 3 * b) {j : Nat} (hj : j < 3) : -(excess J b + (3 * b - n)) ≤ dev J b j ∧ dev J b j ≤ excess J b := by
  have s := dev_sum hJ b
  have h1 := pos_nonneg (dev J b 0)
  have h2 := pos_nonneg (dev J b 1)
  have h3 := pos_nonneg (dev J b 2)
  have k1 := le_pos (dev J b 0)
  have k2 := le_pos (dev J b 1)
  have k3 := le_pos (dev J b 2)
  unfold excess
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega
theorem excess_small {n : Nat} {J : Fin n → Nat} {b : Nat} (h : ∀ j, j < 3 → 1000 * gs J j ≤ 1001 * b) : 100 * excess J b ≤ b := by
  have f : ∀ i, 1000 * gs J i ≤ 1001 * b → 1000 * pos (dev J b i) ≤ b := by
    intro i r; unfold pos dev; split <;> omega
  have f0 := f 0 (h 0 (by decide))
  have f1 := f 1 (h 1 (by decide))
  have f2 := f 2 (h 2 (by decide))
  unfold excess; omega
theorem dev_neg {n : Nat} {J : Fin n → Nat} {b j : Nat} (h : excess J b = 0) (hj : j < 3) : dev J b j ≤ 0 := by
  have p0 := pos_nonneg (dev J b 0)
  have p1 := pos_nonneg (dev J b 1)
  have p2 := pos_nonneg (dev J b 2)
  have q0 := le_pos (dev J b 0)
  have q1 := le_pos (dev J b 1)
  have q2 := le_pos (dev J b 2)
  unfold excess at h
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega
/-- all numbers of missing vertices are at most 2 -/
theorem dev_two {n : Nat} {J : Fin n → Nat} (hJ : ∀ w, J w < 3) {b : Nat} (h : excess J b = 0) (hn : 3 * b ≤ n + 2) {j : Nat} (hj : j < 3) : -2 ≤ dev J b j := by
  have s := dev_sum hJ b
  have h0 := dev_neg h (by decide : 0 < 3)
  have h1 := dev_neg h (by decide : 1 < 3)
  have h2 := dev_neg h (by decide : 2 < 3)
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega
theorem dev_one {n : Nat} {J : Fin n → Nat} (hJ : ∀ w, J w < 3) {b : Nat} (h : excess J b = 0) (hn : 3 * b ≤ n + 1) {j : Nat} (hj : j < 3) : -1 ≤ dev J b j := by
  have s := dev_sum hJ b
  have h0 := dev_neg h (by decide : 0 < 3)
  have h1 := dev_neg h (by decide : 1 < 3)
  have h2 := dev_neg h (by decide : 2 < 3)
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega
theorem dev_none {n : Nat} {J : Fin n → Nat} (hJ : ∀ w, J w < 3) {b : Nat} (h : excess J b = 0) (hn : 3 * b = n) {j : Nat} (hj : j < 3) : dev J b j = 0 := by
  have s := dev_sum hJ b
  have h0 := dev_neg h (by decide : 0 < 3)
  have h1 := dev_neg h (by decide : 1 < 3)
  have h2 := dev_neg h (by decide : 2 < 3)
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega
/-- two vertices are missing: in different groups or in the same group -/
theorem dev_cases {n : Nat} {J : Fin n → Nat} (hJ : ∀ w, J w < 3) {b : Nat} (h : excess J b = 0) (hn : n + 2 = 3 * b) :
    (∀ j, j < 3 → -1 ≤ dev J b j) ∨ ∃ j, j < 3 ∧ dev J b j = -2 ∧ dev J b (pl j 1) = 0 ∧ dev J b (pl j 2) = 0 := by
  have s := dev_sum hJ b
  have h0 := dev_neg h (by decide : 0 < 3)
  have h1 := dev_neg h (by decide : 1 < 3)
  have h2 := dev_neg h (by decide : 2 < 3)
  by_cases k0 : dev J b 0 = -2
  · exact Or.inr ⟨0, by decide, k0, (by omega : dev J b 1 = 0), (by omega : dev J b 2 = 0)⟩
  · by_cases k1 : dev J b 1 = -2
    · exact Or.inr ⟨1, by decide, k1, (by omega : dev J b 2 = 0), (by omega : dev J b 0 = 0)⟩
    · by_cases k2 : dev J b 2 = -2
      · exact Or.inr ⟨2, by decide, k2, (by omega : dev J b 0 = 0), (by omega : dev J b 1 = 0)⟩
      · refine Or.inl fun j hj => ?_
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega
/-- at most one group is too small -/
theorem dev_single {n : Nat} {J : Fin n → Nat} (hJ : ∀ w, J w < 3) {b : Nat} (h : excess J b = 0) (hn : 3 * b ≤ n + 1) : ∃ c, c < 3 ∧ ∀ j, j < 3 → dev J b j = -1 → j = c := by
  have s := dev_sum hJ b
  have h0 := dev_neg h (by decide : 0 < 3)
  have h1 := dev_neg h (by decide : 1 < 3)
  have h2 := dev_neg h (by decide : 2 < 3)
  by_cases k0 : dev J b 0 = -1
  · refine ⟨0, by decide, fun j hj r => ?_⟩
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega
  · by_cases k1 : dev J b 1 = -1
    · refine ⟨1, by decide, fun j hj r => ?_⟩
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega
    · refine ⟨2, by decide, fun j hj r => ?_⟩
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega

/-! ## The number of crossings of the construction, and the number of pairs in the groups -/
/-- `2 * ⌊(m - 1) (m - 2) / 6⌋` for `m = 3 a - d` with `d = 0, 1, 2` -/
def tri (a d : Int) : Int := 3 * (a * a) - (2 * d + 3) * a + 2 * d
/-- the first factor in the number of crossings of the construction -/
theorem floor_any {m a : Nat} (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 2) (h0 : 1 ≤ m) : 2 * (((m - 1) * (m - 2) / 6 : Nat) : Int) ≤ tri a (3 * a - m) := by
  have h1 : 6 * ((m - 1) * (m - 2) / 6) ≤ (m - 1) * (m - 2) := Nat.mul_div_le _ _
  generalize (m - 1) * (m - 2) / 6 = x at *
  obtain ⟨d, rfl⟩ : ∃ d, a = d + 1 := ⟨a - 1, by omega⟩
  have h2 : ((d + 1 : Nat) : Int) = d + 1 := by omega
  rw [h2]
  unfold tri
  rcases (by omega : m = 3 * d + 3 ∨ m = 3 * d + 2 ∨ m = 3 * d + 1) with rfl | rfl | rfl
  · rw [(by omega : 3 * d + 3 - 1 = 3 * d + 2), (by omega : 3 * d + 3 - 2 = 3 * d + 1)] at h1
    have h3 : (6 * x : Int) ≤ (3 * d + 2) * (3 * d + 1) := by exact_mod_cast h1
    have e : ((3 * d + 3 : Nat) : Int) = 3 * d + 3 := by omega
    rw [e]; grind
  · rw [(by omega : 3 * d + 2 - 1 = 3 * d + 1), (by omega : 3 * d + 2 - 2 = 3 * d)] at h1
    have h3 : (6 * x : Int) ≤ (3 * d + 1) * (3 * d) := by exact_mod_cast h1
    have e : ((3 * d + 2 : Nat) : Int) = 3 * d + 2 := by omega
    rw [e]; grind
  · rw [(by omega : 3 * d + 1 - 1 = 3 * d)] at h1
    have e : ((3 * d + 1 : Nat) : Int) = 3 * d + 1 := by omega
    rw [e]
    by_cases k : d = 0
    · subst k; omega
    · obtain ⟨g, rfl⟩ : ∃ g, d = g + 1 := ⟨d - 1, by omega⟩
      rw [(by omega : 3 * (g + 1) + 1 - 2 = 3 * g + 2)] at h1
      have h3 : (6 * x : Int) ≤ (3 * (g + 1)) * (3 * g + 2) := by exact_mod_cast h1
      have e2 : ((g + 1 : Nat) : Int) = g + 1 := by omega
      rw [e2]; grind
/-- the squares of the deviations -/
def sqd {n : Nat} (J : Fin n → Nat) (b : Nat) : Int := dev J b 0 * dev J b 0 + dev J b 1 * dev J b 1 + dev J b 2 * dev J b 2
/-- number of pairs of vertices in the same group -/
theorem pairs_eq {n b : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool} (o : Ord J R) (hJ : ∀ w, J w < 3) :
    2 * (su fun v => su fun w => bi (R v w)) = tri b (3 * b - n) + (sqd J b - (3 * b - n)) := by
  have k := o.pairs hJ fun _ => 1
  rw [su_congr fun v => su_congr fun w => Int.mul_one (bi (R v w))] at k
  have s := size_sum hJ
  rw [k]
  unfold sqd dev tri
  have e : gs J 0 = n - gs J 1 - gs J 2 := by omega
  rw [e]; grind
theorem sqd_le {n b : Nat} {J : Fin n → Nat} (hJ : ∀ w, J w < 3) (hn : n ≤ 3 * b) : 0 ≤ sqd J b - (3 * b - n) ∧ sqd J b ≤ 3 * ((excess J b + (3 * b - n)) * (excess J b + (3 * b - n))) := by
  have e := fun j (hj : j < 3) => dev_le hJ hn hj
  have f := fun j (hj : j < 3) => sq_le (x := dev J b j) (y := excess J b + (3 * b - n)) ⟨(e j hj).1, by have := (e j hj).2; omega⟩
  have f0 := f 0 (by decide)
  have f1 := f 1 (by decide)
  have f2 := f 2 (by decide)
  have g : ∀ x : Int, -x ≤ x * x := by
    intro x
    rcases (by omega : 0 ≤ x ∨ x ≤ -1) with r | r
    · have := mul_self_nonneg x; omega
    · have := Int.mul_nonneg (by omega : 0 ≤ -x) (by omega : 0 ≤ -x - 1); grind
  have g0 := g (dev J b 0)
  have g1 := g (dev J b 1)
  have g2 := g (dev J b 2)
  have s := dev_sum hJ b
  unfold sqd; omega
/-- If the sizes of the groups are not as equal as possible, one group is too large. -/
theorem sqd_small {n b : Nat} {J : Fin n → Nat} (hJ : ∀ w, J w < 3) (hd : (3 * b - n : Int) = 0 ∨ (3 * b - n : Int) = 1) :
    0 ≤ sqd J b - (3 * b - n) ∧ sqd J b - (3 * b - n) ≤ 12 * (excess J b * excess J b) := by
  have e := sqd_le hJ (b := b) (by omega)
  refine ⟨e.1, ?_⟩
  have X0 := excess_nonneg J b
  rcases hd with d | d
  · rw [d, Int.add_zero] at e; rw [d]
    have := mul_self_nonneg (excess J b)
    omega
  · rw [d] at e ⊢
    rcases (by omega : excess J b = 0 ∨ 1 ≤ excess J b) with g | g
    · have e0 := (dev_le hJ (b := b) (by omega) (by decide : 0 < 3))
      have e1 := (dev_le hJ (b := b) (by omega) (by decide : 1 < 3))
      have e2 := (dev_le hJ (b := b) (by omega) (by decide : 2 < 3))
      have s := dev_sum hJ b
      rw [g, d] at e0 e1 e2
      rw [g]
      unfold sqd
      rcases (by omega : dev J b 0 = 0 ∨ dev J b 0 = -1) with r0 | r0 <;> rcases (by omega : dev J b 1 = 0 ∨ dev J b 1 = -1) with r1 | r1 <;> rcases (by omega : dev J b 2 = 0 ∨ dev J b 2 = -1) with r2 | r2 <;>
        rw [r0, r1, r2] <;> first | (exfalso; omega) | decide
    · have h1 : (excess J b + 1) * (excess J b + 1) ≤ 2 * excess J b * (2 * excess J b) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      have h2 : 2 * excess J b * (2 * excess J b) = 4 * (excess J b * excess J b) := by grind
      omega
theorem sqd_two {n : Nat} {J : Fin n → Nat} (hJ : ∀ w, J w < 3) {b : Nat} (h : excess J b = 0) (hn : 3 * b ≤ n + 2) : 0 ≤ sqd J b - (3 * b - n) ∧ sqd J b - (3 * b - n) ≤ 2 := by
  have s := dev_sum hJ b
  have h0 := dev_neg h (by decide : 0 < 3)
  have h1 := dev_neg h (by decide : 1 < 3)
  have h2 := dev_neg h (by decide : 2 < 3)
  unfold sqd
  rcases (by omega : dev J b 0 = 0 ∨ dev J b 0 = -1 ∨ dev J b 0 = -2) with r0 | r0 | r0 <;> rcases (by omega : dev J b 1 = 0 ∨ dev J b 1 = -1 ∨ dev J b 1 = -2) with r1 | r1 | r1 <;>
    rcases (by omega : dev J b 2 = 0 ∨ dev J b 2 = -1 ∨ dev J b 2 = -2) with r2 | r2 | r2 <;> rw [r0, r1, r2] at s <;> rw [r0, r1, r2] <;> first | (exfalso; omega) | (constructor <;> omega)

/-! ## Pairs of vertices of a group whose word is not balanced because another group is too large -/
theorem group_square {g b : Int} (hb : 100 ≤ b) (h : 999 * b ≤ 1000 * g) : 2 * (b * b) ≤ 3 * (g * (g - 1)) := by
  have h1 : 0 ≤ (1000 * g - 999 * b) * b := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (1000 * g - 999 * b) * g := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (b - 100) * b := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (g - 50) * g := Int.mul_nonneg (by omega) (by omega)
  grind
theorem weigh {g b x : Int} (hx : 0 ≤ x) (h : 2 * (b * b) ≤ 3 * (g * (g - 1))) : 2 * (b * b * x) ≤ g * ((g - 1) * (3 * x)) := by
  have := Int.mul_le_mul_of_nonneg_right h hx
  grind
/-- `F i` is the number of vertices that the group `i` of the other part has too many -/
theorem gain_large {n b : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool} (o : Ord J R) (hJ : ∀ w, J w < 3) (hb : 100 ≤ b) (hs : ∀ j, j < 3 → 999 * (b : Int) ≤ 1000 * gs J j) (F : Nat → Int) (hF : ∀ i, 0 ≤ F i) (z : Int) (φ : Nat → Nat)
    (hφ : (φ 0 = 1 ∧ φ 1 = 2 ∧ φ 2 = 0) ∨ (φ 0 = 2 ∧ φ 1 = 0 ∧ φ 2 = 1)) (hz : z = F 0 + F 1 + F 2) :
    2 * ((b : Int) * z * (b * z)) ≤ 9 * su fun v => su fun w => bi (R v w) * (2 * (F (φ (J v)) * (F (φ (J v)) + 1))) := by
  have k := o.pairs hJ fun j => 2 * (F (φ j) * (F (φ j) + 1))
  have g := fun j (hj : j < 3) => weigh (Int.mul_nonneg (hF (φ j)) (by have := hF (φ j); omega : 0 ≤ F (φ j) + 1)) (group_square (by omega : (100 : Int) ≤ b) (hs j hj))
  have g0 := g 0 (by decide)
  have g1 := g 1 (by decide)
  have g2 := g 2 (by decide)
  have s := Int.mul_le_mul_of_nonneg_left (sq3 (F 0) (F 1) (F 2)) (mul_self_nonneg (b : Int))
  have f := fun i => Int.mul_nonneg (mul_self_nonneg (b : Int)) (hF i)
  have f0 := f 0
  have f1 := f 1
  have f2 := f 2
  rw [hz]
  rcases hφ with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;> rw [e0] at g0 <;> rw [e1] at g1 <;> rw [e2] at g2 <;> simp only [e0, e1, e2] at k <;> grind
end BookCrossing.Stable
