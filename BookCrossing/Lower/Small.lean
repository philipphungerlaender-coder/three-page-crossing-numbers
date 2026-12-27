import BookCrossing.Lower.Clean
/-!
# The surplus is small

`Main.parts`: the formula for the number of crossings in the main case. If a drawing has fewer crossings than claimed, its surplus is less than `a / 1000`, and the wrong edges between opposite groups end
at the first vertices of `B_{c+1}` and the last vertices of `B_c` (`Main.small`).
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-! ## Numbers -/
/-- what we need of the size of `a` and `L` -/
theorem Big.sizes {C : Int} {L a b : Nat} (z : Big C L a b) : ∃ P : Int, P = (C + 1) * (C + 1) ∧ 4 ≤ P ∧ C ≤ P ∧ C * P ≤ P * P ∧ 10000000000000000 * (P * P) ≤ a ∧ 10000000000000000 * (P * P) ≤ L ∧ P ≤ P * P := by
  have hC := z.hC
  have h1 := z.ha
  have h2 := z.hL
  unfold G0 at h1 h2
  have p1 := Int.mul_le_mul (by omega : 2 ≤ C + 1) (by omega : 2 ≤ C + 1) (by omega) (by omega)
  have p2 := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ C + 1) (by omega : 0 ≤ C + 1)
  generalize hP : (C + 1) * (C + 1) = P at *
  have p3 := Int.mul_le_mul p1 p1 (by omega) (by omega)
  have p4 := Int.mul_le_mul_of_nonneg_right p3 (mul_self_nonneg P)
  have p5 := Int.mul_le_mul_of_nonneg_right (by omega : C ≤ P) (by omega : 0 ≤ P)
  have p6 := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ P) (by omega : 0 ≤ P)
  exact ⟨P, rfl, by omega, by omega, p5, by omega, by omega, by omega⟩
/-- a first bound for the surplus `T` -/
theorem first_num {C P L a b T gl gr k l V : Int} (_hC : 0 ≤ C) (hCP : C * P ≤ P * P) (hP : 4 ≤ P) (ha : 10000000000000000 * (P * P) ≤ a) (hL : 10000000000000000 * (P * P) ≤ L) (hab : a ≤ b)
    (hk : 0 ≤ k) (hl : 0 ≤ l) (hkl : k + l ≤ C) (hV : -(b + 1) ≤ V) (h1 : L * (k * V) ≤ L * gl + 2 * (k * (a * b))) (h2 : L * (l * V) ≤ L * gr + 2 * (l * (a * b))) (h : T + 4 * gl + 4 * gr ≤ 0) :
    10000000 * (P * T) ≤ a * b := by
  have PP := Int.mul_le_mul hP hP (by omega) (by omega)
  have L0 : 0 < L := by omega
  have ab0 : 0 ≤ a * b := Int.mul_nonneg (by omega) (by omega)
  have ab1 : 0 ≤ L * (a * b) := Int.mul_nonneg (by omega) ab0
  have e1 := Int.mul_le_mul_of_nonneg_left h (by omega : 0 ≤ L)
  have e2 := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left hV (by omega : 0 ≤ k + l)) (by omega : 0 ≤ L)
  have e3 := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right hkl (by omega : 0 ≤ b + 1)) (by omega : 0 ≤ L)
  have e4 := Int.mul_le_mul_of_nonneg_right hkl ab0
  -- `L T ≤ 4 C L (b + 1) + 8 C a b`
  have e5 : L * T ≤ 4 * (L * (C * (b + 1))) + 8 * (C * (a * b)) := by grind
  have e6 := Int.mul_le_mul_of_nonneg_left e5 (by omega : 0 ≤ P)
  have e7 : P * (4 * (L * (C * (b + 1))) + 8 * (C * (a * b))) = 4 * (L * (C * P * (b + 1))) + 8 * (C * P * (a * b)) := by grind
  have f1 := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right hCP (by omega : 0 ≤ b + 1)) (by omega : 0 ≤ L)
  have f2 := Int.mul_le_mul_of_nonneg_right hCP ab0
  have f3 := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left (by omega : b + 1 ≤ 2 * b) (by omega : 0 ≤ P * P)) (by omega : 0 ≤ L)
  have f4 := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right ha (by omega : 0 ≤ b)) (by omega : 0 ≤ L)
  have f5 := Int.mul_le_mul_of_nonneg_right hL ab0
  have f6 : L * (P * P * (2 * b)) = 2 * (L * (P * P * b)) := by grind
  have f7 : L * (10000000000000000 * (P * P) * b) = 10000000000000000 * (L * (P * P * b)) := by grind
  have f8 : 10000000000000000 * (P * P) * (a * b) = 10000000000000000 * (P * P * (a * b)) := by grind
  have g1 : L * (10000000 * (P * T)) = 10000000 * (P * (L * T)) := by grind
  refine Int.le_of_mul_le_mul_left (a := L) ?_ L0
  omega
/-- the bound for the surplus `T` if at least one half of it is left over -/
theorem second_num {C P a T gl gr k l v w R R' s X X' N N' : Int} (hP : P = (C + 1) * (C + 1)) (hC : 1 ≤ C) (hCP : C * P ≤ P * P) (ha : 10000000000000000 * (P * P) ≤ a) (hs : 1 ≤ s) (hs' : 1000000 * (2 * P * (s - 1)) ≤ 4 * a)
    (hk : 0 ≤ k) (hk' : k ≤ C) (hl : 0 ≤ l) (hl' : l ≤ C) (hT : 0 ≤ T) (hN : 0 ≤ N) (hN' : 0 ≤ N') (n1 : 10000000 * (P * N) ≤ a) (n2 : 10000000 * (P * N') ≤ a)
    (h1 : 8 * v + 8 * ((2 * a - 1 - s) * R) ≤ 8 * gl + X + 2 * (2 * C + N) * (8 * ((k + 1) * (k + 1))) + 2 * (2 * k) * (8 * (k * k)))
    (h2 : 8 * w + 8 * ((2 * a - 1 - s) * R') ≤ 8 * gr + X' + 2 * (2 * C + N') * (8 * ((l + 1) * (l + 1))) + 2 * (2 * l) * (8 * (l * l))) (h3 : X + X' ≤ T)
    (h4 : 4 * gl + 4 * gr + T < 4 * v + 4 * w + 4 * ((a - 1) * (k * k - k)) + 4 * ((a - 1) * (l * l - l))) (h5 : k * k ≤ 2 * R + k) (h6 : l * l ≤ 2 * R' + l) :
    1000 * T ≤ a ∧ 2 * R = k * k - k ∧ 2 * R' = l * l - l := by
  have P0 : 4 ≤ P := by rw [hP]; have := Int.mul_le_mul (by omega : 2 ≤ C + 1) (by omega : 2 ≤ C + 1) (by omega) (by omega); omega
  have PP := Int.mul_le_mul P0 P0 (by omega) (by omega)
  have CC := mul_self_nonneg C
  have k2 : ∀ x : Int, 0 ≤ x → x ≤ C → (x + 1) * (x + 1) ≤ P ∧ x * x ≤ P ∧ 0 ≤ x * x ∧ 0 ≤ (x + 1) * (x + 1) ∧ x * (x * x) ≤ P * P := fun x x0 x1 => by
    have q1 := Int.mul_le_mul (by omega : x + 1 ≤ C + 1) (by omega : x + 1 ≤ C + 1) (by omega) (by omega)
    have q2 := Int.mul_le_mul (by omega : x ≤ x + 1) (by omega : x ≤ x + 1) x0 (by omega)
    have q3 := mul_self_nonneg x
    have q4 := Int.mul_le_mul x1 (by omega : x * x ≤ P) q3 (by omega)
    exact ⟨by omega, by omega, q3, by omega, by omega⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := k2 k hk hk'
  obtain ⟨b1, b2, b3, b4, b5⟩ := k2 l hl hl'
  -- the errors
  have err : ∀ x M : Int, (x + 1) * (x + 1) ≤ P → 0 ≤ (x + 1) * (x + 1) → x * (x * x) ≤ P * P → 0 ≤ M → 10000000 * (P * M) ≤ a → 100000 * (2 * (2 * C + M) * (8 * ((x + 1) * (x + 1))) + 2 * (2 * x) * (8 * (x * x))) ≤ a := fun x M x1 x2 x3 M0 M1 => by
    have q1 := Int.mul_le_mul_of_nonneg_left x1 (by omega : 0 ≤ 2 * C + M)
    have q2 : (2 * C + M) * P = 2 * (C * P) + P * M := by grind
    have q3 : 2 * (2 * C + M) * (8 * ((x + 1) * (x + 1))) = 16 * ((2 * C + M) * ((x + 1) * (x + 1))) := by grind
    have q4 : 2 * (2 * x) * (8 * (x * x)) = 32 * (x * (x * x)) := by grind
    rw [q3, q4]; omega
  have E1 := err k N a1 a4 a5 hN n1
  have E2 := err l N' b1 b4 b5 hN' n2
  rw [Int.add_assoc] at h1 h2
  generalize 2 * (2 * C + N) * (8 * ((k + 1) * (k + 1))) + 2 * (2 * k) * (8 * (k * k)) = E at *
  generalize 2 * (2 * C + N') * (8 * ((l + 1) * (l + 1))) + 2 * (2 * l) * (8 * (l * l)) = E' at *
  -- the parameter `s`
  have s1 : 1000000 * ((s - 1) * (k * k - k + (l * l - l))) ≤ 4 * a := by
    have := Int.mul_le_mul_of_nonneg_left (by omega : k * k - k + (l * l - l) ≤ 2 * P) (by omega : 0 ≤ s - 1)
    grind
  have s2 : s ≤ a := by
    have := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ 2 * P) (by omega : 0 ≤ s - 1)
    omega
  -- `r` and `r'` count the wrong edges at the wrong places
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * R - (k * k - k) := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r, r = 2 * R' - (l * l - l) := ⟨_, rfl⟩
  have t1 : 8 * ((2 * a - 1 - s) * R) = 4 * ((2 * a - 1 - s) * r) + 4 * ((2 * a - 1 - s) * (k * k - k)) := by rw [hr]; grind
  have t2 : 8 * ((2 * a - 1 - s) * R') = 4 * ((2 * a - 1 - s) * r') + 4 * ((2 * a - 1 - s) * (l * l - l)) := by rw [hr']; grind
  have t3 : 8 * ((a - 1) * (k * k - k)) = 4 * ((2 * a - 1 - s) * (k * k - k)) + 4 * ((s - 1) * (k * k - k)) := by grind
  have t4 : 8 * ((a - 1) * (l * l - l)) = 4 * ((2 * a - 1 - s) * (l * l - l)) + 4 * ((s - 1) * (l * l - l)) := by grind
  have t5 : (s - 1) * (k * k - k + (l * l - l)) = (s - 1) * (k * k - k) + (s - 1) * (l * l - l) := Int.mul_add _ _ _
  have u1 := Int.mul_nonneg (by omega : 0 ≤ 2 * a - 1 - s) (by omega : 0 ≤ r)
  have u2 := Int.mul_nonneg (by omega : 0 ≤ 2 * a - 1 - s) (by omega : 0 ≤ r')
  have main : T + 4 * ((2 * a - 1 - s) * r) + 4 * ((2 * a - 1 - s) * r') < 4 * ((s - 1) * (k * k - k + (l * l - l))) + E + E' := by omega
  refine ⟨by omega, ?_, ?_⟩
  · rcases (by omega : r = 0 ∨ 1 ≤ r) with g | g
    · omega
    · have := Int.mul_le_mul_of_nonneg_left g (by omega : 0 ≤ 2 * a - 1 - s); omega
  · rcases (by omega : r' = 0 ∨ 1 ≤ r') with g | g
    · omega
    · have := Int.mul_le_mul_of_nonneg_left g (by omega : 0 ≤ 2 * a - 1 - s); omega

section
variable {m n L a b : Nat} {C : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int}
/-- there are no correction terms in the main case -/
theorem Main.dx_none (h : Main C L a b D sb sa c μ τ β) : Q4 (fun v w s t => bi (DX D sb sa v s w t)) = 0 := by
  have pp := pl_12 h.hc
  refine su_zero fun v => su_zero fun w => su_zero fun s => su_zero fun t => bi_false ?_
  cases e : DX D sb sa v s w t
  · rfl
  · exfalso
    obtain ⟨o1, o2, o3, o4, o5⟩ := dx_op e
    have ty : ∀ q p, OP D sb sa q p = true → (off D sb sa q p = 2 ∧ gb sb q = pl c 1) ∨ (off D sb sa q p = 1 ∧ gb sb q = c) := fun q p r => by
      have k := op_types (D := D) (sb := sb) (sa := sa) q p
      rw [r, bi_true (p := true) rfl] at k
      cases r1 : OL (gb sb) (ga sa) (off D sb sa) q p
      · cases r2 : OR (gb sb) (ga sa) (off D sb sa) q p
        · rw [r1, r2] at k; exact absurd k (by decide)
        · exact Or.inr ⟨beq_iff.1 (Bool.and_eq_true_iff.1 r2).2, (h.hO' q p r2).1⟩
      · exact Or.inl ⟨beq_iff.1 (Bool.and_eq_true_iff.1 r1).2, (h.hO q p r1).1⟩
    rcases ty v s o1 with x | x <;> rcases ty w t o2 with y | y
    · exact o3 (x.2.trans y.2.symm)
    · exact o4 ⟨x.1, y.1, by rw [x.2, y.2, pp.2.1]⟩
    · exact o5 ⟨x.1, y.1, by rw [x.2, y.2, pp.2.1]⟩
    · exact o3 (x.2.trans y.2.symm)
/-- the wrong edges at the two corners cross -/
theorem Main.dp_ge (h : Main C L a b D sb sa c μ τ β) : 2 * (ct (OL (gb sb) (ga sa) (off D sb sa)) * ct (OR (gb sb) (ga sa) (off D sb sa))) ≤ Q4 fun v w s t => bi (DP D sb sa v s w t) := by
  have pp := pl_12 h.hc
  have hc := h.hc
  have ne1 : pl c 1 ≠ c := by have : pl c 1 = (c + 1) % 3 := rfl; omega
  have e : 2 * (ct (OL (gb sb) (ga sa) (off D sb sa)) * ct (OR (gb sb) (ga sa) (off D sb sa))) =
      Q4 fun v w s t => bi (OL (gb sb) (ga sa) (off D sb sa) v s) * bi (OR (gb sb) (ga sa) (off D sb sa) w t) + bi (OR (gb sb) (ga sa) (off D sb sa) v s) * bi (OL (gb sb) (ga sa) (off D sb sa) w t) := by
    rw [q4_add, q4_mid, q4_mid]
    simp only [su_smul, su_smul']
    unfold ct; grind
  rw [e]
  refine su_le fun v => su_le fun w => su_le fun s => su_le fun t => ?_
  have x1 : OL (gb sb) (ga sa) (off D sb sa) v s = true → OR (gb sb) (ga sa) (off D sb sa) w t = true → DP D sb sa v s w t = true := fun r1 r2 => by
    have j1 := (h.hO v s r1).1
    have j2 := (h.hO' w t r2).1
    exact dp_true (ol_op v s r1) (or_op w t r2) (by rw [j1, j2]; exact ne1) (Or.inl ⟨beq_iff.1 (Bool.and_eq_true_iff.1 r1).2, beq_iff.1 (Bool.and_eq_true_iff.1 r2).2, by rw [j1, j2, pp.2.1]⟩)
  have x2 : OR (gb sb) (ga sa) (off D sb sa) v s = true → OL (gb sb) (ga sa) (off D sb sa) w t = true → DP D sb sa v s w t = true := fun r1 r2 => by
    have j1 := (h.hO' v s r1).1
    have j2 := (h.hO w t r2).1
    exact dp_true (or_op v s r1) (ol_op w t r2) (by rw [j1, j2]; exact ne1.symm) (Or.inr ⟨beq_iff.1 (Bool.and_eq_true_iff.1 r1).2, beq_iff.1 (Bool.and_eq_true_iff.1 r2).2, by rw [j1, j2, pp.2.1]⟩)
  have n0 := bi_nonneg (DP D sb sa v s w t)
  show bi (OL (gb sb) (ga sa) (off D sb sa) v s) * bi (OR (gb sb) (ga sa) (off D sb sa) w t) + bi (OR (gb sb) (ga sa) (off D sb sa) v s) * bi (OL (gb sb) (ga sa) (off D sb sa) w t) ≤ bi (DP D sb sa v s w t)
  cases r1 : OL (gb sb) (ga sa) (off D sb sa) v s
  · rw [bi_false (p := false) rfl, Int.zero_mul, Int.zero_add, ← bi_and]
    exact bi_le fun r => x2 (Bool.and_eq_true_iff.1 r).1 (Bool.and_eq_true_iff.1 r).2
  · have r3 : OR (gb sb) (ga sa) (off D sb sa) v s = false := Bool.eq_false_iff.2 fun r3 => ne1 ((h.hO v s r1).1.symm.trans (h.hO' v s r3).1)
    rw [r3, bi_false (p := false) rfl, Int.zero_mul, Int.add_zero, bi_true (p := true) rfl, Int.one_mul]
    exact bi_le fun r => x1 r1 r
/-- **The number of crossings in the main case.** -/
theorem Main.parts (h : Main C L a b D sb sa c μ τ β) :
    tri a (3 * a - m) * tri b (3 * b - n) + 4 * gL D sb sa + 4 * gR D sb sa + surplus D sb sa a b + 4 * (ct (OL (gb sb) (ga sa) (off D sb sa)) * ct (OR (gb sb) (ga sa) (off D sb sa))) ≤ 4 * crossings D := by
  have k := h.few.near.parts h.few.hI
  have d := h.dp_ge
  have sY := rot3 (dev (gb sb) b) h.hc
  rw [dev_sum (gb_lt sb) b, h.u0, h.u1, h.u2] at sY
  have sq : sqd (gb sb) b = dev (gb sb) b c * dev (gb sb) b c + dev (gb sb) b (pl c 1) * dev (gb sb) b (pl c 1) + dev (gb sb) b (pl c 2) * dev (gb sb) b (pl c 2) :=
    (rot3 (fun j => dev (gb sb) b j * dev (gb sb) b j) h.hc).symm
  have z : sqd (gb sb) b - (3 * b - n) = 0 := by
    rw [sq, h.u0, h.u1, h.u2]
    obtain ⟨m1, m2, m3⟩ := h.μ01
    rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl <;> rcases m3 with rfl | rfl <;> omega
  rw [z, h.dx_none, Int.mul_zero] at k
  omega

/-- `surplus` as a sum over all groups, beginning with the group `c` -/
theorem Close.surplus_rot (h : Close L a b D sb sa) (hc : c < 3) : surplus D sb sa a b =
    (SXB D sb sa a c + SXB D sb sa a (pl c 1) + SXB D sb sa a (pl c 2)) + (SXA D sb sa b c + SXA D sb sa b (pl c 1) + SXA D sb sa b (pl c 2)) +
      4 * ((SQR D sb sa c + SQR D sb sa (pl c 1) + SQR D sb sa (pl c 2)) + (SQL D sb sa c + SQL D sb sa (pl c 1) + SQL D sb sa (pl c 2))) := by
  rw [h.surplus_eq, rot3 (SXB D sb sa a) hc, rot3 (SXA D sb sa b) hc, rot3 (SQR D sb sa) hc, rot3 (SQL D sb sa) hc]
theorem surplus_nonneg : 0 ≤ surplus D sb sa a b := by
  have := surplus_parts (D := D) (sb := sb) (sa := sa) (a := a) (b := b)
  unfold surplus; omega
/-- the numbers of the wrong edges at the two corners -/
theorem Main.few_edges (h : Main C L a b D sb sa c μ τ β) : 0 ≤ ct (OL (gb sb) (ga sa) (off D sb sa)) ∧ 0 ≤ ct (OR (gb sb) (ga sa) (off D sb sa)) ∧ ct (OL (gb sb) (ga sa) (off D sb sa)) + ct (OR (gb sb) (ga sa) (off D sb sa)) ≤ C :=
  ⟨ct_nonneg _, ct_nonneg _, by rw [ct_types]; exact h.few.hM⟩

/-- **A first lower bound for one side.** -/
theorem Main.crude (h : Main C L a b D sb sa c μ τ β) (hL : 1000 ≤ L) (ha : 100 ≤ a) (hb : 100 ≤ b) {s : Int} (hs : 4 * (a : Int) ≤ s * L) (hs' : s ≤ 2 * a - 1) :
    (L : Int) * (ct (OL (gb sb) (ga sa) (off D sb sa)) * -(b + 1)) ≤ L * gL D sb sa + 2 * (ct (OL (gb sb) (ga sa) (off D sb sa)) * (a * b)) := by
  obtain ⟨p1, hp, lp⟩ := h.first (by omega)
  have g := h.side_low hL hb hs hp lp
  have k0 := h.few_edges.1
  have tau := h.hτ
  have hbe := h.hβ
  have ek : ct (OL (gb sb) (ga sa) (off D sb sa)) = su fun q => bi (OL (gb sb) (ga sa) (off D sb sa) q p1) := su_congr fun q => by
    have := only (P := fun p => OL (gb sb) (ga sa) (off D sb sa) q p) (p1 := p1) (fun p r => h.ol_first hp lp r) fun _ => 1
    simp only [Int.mul_one] at this; exact this
  -- the losses
  have l1 : (su fun v => su fun w => bi (LB D sb v w) * (bi (OL (gb sb) (ga sa) (off D sb sa) v p1) * lam (gb sb) (ga sa) (off D sb sa) w)) ≤
      ct (OL (gb sb) (ga sa) (off D sb sa)) * su (lam (gb sb) (ga sa) (off D sb sa)) := by
    rw [ek, ← su_smul']
    refine su_le fun v => ?_
    rw [← su_smul]
    refine su_le fun w => ?_
    have := Int.mul_le_mul_of_nonneg_right (bi_01 (LB D sb v w)).2 (Int.mul_nonneg (bi_nonneg (OL (gb sb) (ga sa) (off D sb sa) v p1)) (edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) w).2.2.1)
    omega
  have l2 : (su fun t => bi (LA D sa p1 t) * sig (gb sb) (ga sa) (off D sb sa) t) ≤ su (sig (gb sb) (ga sa) (off D sb sa)) := su_le fun t => by
    have := Int.mul_le_mul_of_nonneg_right (bi_01 (LA D sa p1 t)).2 (edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) t).2.2.1
    omega
  have w2 : ∀ x : Nat, Nat.beq x 2 = true → (!Nat.beq x 0) = true := fun x r => by rw [beq_iff.1 r]; rfl
  have l3 : (L : Int) * su (lam (gb sb) (ga sa) (off D sb sa)) ≤ a * b := Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun w => su_le fun t => bi_le fun r => w2 _ (Bool.and_eq_true_iff.1 r).2) (by omega)) h.few.near.total'
  have l4 : (L : Int) * su (sig (gb sb) (ga sa) (off D sb sa)) ≤ a * b := by
    rw [Int.mul_comm (a : Int)]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun w => su_le fun t => bi_le fun r => w2 _ (Bool.and_eq_true_iff.1 r).2) (by omega)) h.few.near.total_a
  have r0 : 0 ≤ su fun q => bi (OL (gb sb) (ga sa) (off D sb sa) q p1) * lf (LB D sb) q := su_nonneg fun q => Int.mul_nonneg (bi_nonneg _) (lf_nonneg q)
  have r1 := Int.mul_nonneg (by omega : 0 ≤ 2 * (a : Int) - 1 - s) r0
  have v0 : -((b : Int) + 1) ≤ V0 a b β + τ * (a - 1) := by
    unfold V0
    have q1 := Int.mul_nonneg (by omega : 0 ≤ (a : Int)) (by omega : 0 ≤ 1 - β)
    have q2 := Int.mul_nonneg tau.1 (by omega : 0 ≤ (a : Int) - 1)
    omega
  have v1 := Int.mul_le_mul_of_nonneg_left v0 k0
  have m1 := Int.mul_le_mul_of_nonneg_left l2 k0
  have m2 := Int.mul_le_mul_of_nonneg_left (by omega : ct (OL (gb sb) (ga sa) (off D sb sa)) * -((b : Int) + 1) ≤ gL D sb sa + ct (OL (gb sb) (ga sa) (off D sb sa)) * su (lam (gb sb) (ga sa) (off D sb sa)) +
    ct (OL (gb sb) (ga sa) (off D sb sa)) * su (sig (gb sb) (ga sa) (off D sb sa))) (by omega : 0 ≤ (L : Int))
  have m3 := Int.mul_le_mul_of_nonneg_left l3 k0
  have m4 := Int.mul_le_mul_of_nonneg_left l4 k0
  rw [Int.mul_add, Int.mul_add, Int.mul_left_comm (L : Int) (ct _) (su (lam _ _ _)), Int.mul_left_comm (L : Int) (ct _) (su (sig _ _ _))] at m2
  omega

/-- **One side with small losses.** -/
theorem Main.rough (h : Main C L a b D sb sa c μ τ β) (hL : 1000 ≤ L) (hb : 1000 ≤ b) (hab : a ≤ b) {P : Int} (hP : P = (C + 1) * (C + 1)) (hP4 : 4 ≤ P) (hC : 1 ≤ C) (ha : 10000000000000000 * (P * P) ≤ a) (hCP : C ≤ P) (hPP : P ≤ P * P)
    (hT : 10000000 * (P * surplus D sb sa a b) ≤ a * b) {s : Int} (hs : 4 * (a : Int) ≤ s * L) {p1 : Fin m} (hp : ga sa p1 = pl c 2) (lp : lf (LA D sa) p1 = 0) :
    10000000 * (P * TT D sb sa a c) ≤ a ∧
      8 * (ct (OL (gb sb) (ga sa) (off D sb sa)) * (V0 a b β + τ * (a - 1))) + 8 * ((2 * a - 1 - s) * (su fun q => bi (OL (gb sb) (ga sa) (off D sb sa) q p1) * lf (LB D sb) q)) ≤
        8 * gL D sb sa + (SXB D sb sa a (pl c 1) + SXA D sb sa b (pl c 2)) + 2 * (2 * C + TT D sb sa a c) * (8 * ((ct (OL (gb sb) (ga sa) (off D sb sa)) + 1) * (ct (OL (gb sb) (ga sa) (off D sb sa)) + 1)))
          + 2 * (2 * ct (OL (gb sb) (ga sa) (off D sb sa))) * (8 * (ct (OL (gb sb) (ga sa) (off D sb sa)) * ct (OL (gb sb) (ga sa) (off D sb sa)))) := by
  have T0 := surplus_nonneg (D := D) (sb := sb) (sa := sa) (a := a) (b := b)
  have q0 : 0 ≤ TT D sb sa a c := su_nonneg fun _ => bi_nonneg _
  have t1 := Int.mul_le_mul_of_nonneg_right hP4 T0
  have ab1 : (a : Int) * b ≤ b * b := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have ab0 : (1 : Int) * 1 ≤ a * b := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have cl := h.clean hL hb (by omega) (by omega)
  have c1 := Int.mul_le_mul_of_nonneg_left cl (by omega : 0 ≤ P)
  have c2 : (b : Int) * (10000000 * (P * TT D sb sa a c)) = 10000000 * (P * (b * TT D sb sa a c)) := by grind
  have c3 : 10000000 * (P * TT D sb sa a c) ≤ a := Int.le_of_mul_le_mul_left (a := (b : Int)) (by rw [c2, Int.mul_comm (b : Int) a]; omega) (by omega)
  have c4 := Int.mul_le_mul_of_nonneg_right hP4 q0
  refine ⟨c3, ?_⟩
  have fe := h.few_edges
  have g := h.side_low hL (by omega) hs hp lp
  have la := h.loss_a (by omega) hp lp (k := ct (OL (gb sb) (ga sa) (off D sb sa))) (N0 := 2 * C + TT D sb sa a c) fe.1 (by omega) (by omega)
  have lb := h.loss_b hp lp
  omega

theorem mir_ctL (h : Close L a b D sb sa) : ct (OL (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (mir D) (fun v => 6 - sb v) fun s => 6 - sa s)) = ct (OR (gb sb) (ga sa) (off D sb sa)) :=
  su_congr fun q => su_congr fun p => congrArg bi (mir_OL h q p)
theorem mir_ctR (h : Close L a b D sb sa) : ct (OR (gb fun v => 6 - sb v) (ga fun s => 6 - sa s) (off (mir D) (fun v => 6 - sb v) fun s => 6 - sa s)) = ct (OL (gb sb) (ga sa) (off D sb sa)) :=
  su_congr fun q => su_congr fun p => congrArg bi (mir_OR h q p)
theorem mir_index (hc : c < 3) : (3 - pl (2 - c) 1) % 3 = c ∧ 2 - pl (2 - c) 2 = pl c 1 ∧ (3 - pl (2 - c) 2) % 3 = pl c 2 ∧ 2 - pl (2 - c) 1 = pl c 2 :=
  (by decide : ∀ c, c < 3 → (3 - pl (2 - c) 1) % 3 = c ∧ 2 - pl (2 - c) 2 = pl c 1 ∧ (3 - pl (2 - c) 2) % 3 = pl c 2 ∧ 2 - pl (2 - c) 1 = pl c 2) c hc
/-- the sum of the ranks of the vertices with a wrong edge to `p` -/
def RR (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (p : Fin m) : Int := su fun q => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * lf (LB D sb) q

/-- **The surplus is small**, and the wrong edges between opposite groups end at the first vertices of `B_{c+1}` and the last vertices of `B_c`. -/
theorem Main.small (h : Main C L a b D sb sa c μ τ β) (z : Big C L a b) (h0 : surplus D sb sa a b + 4 * gL D sb sa + 4 * gR D sb sa ≤ 0)
    (h1 : 4 * gL D sb sa + 4 * gR D sb sa + surplus D sb sa a b < 4 * (ct (OL (gb sb) (ga sa) (off D sb sa)) * (V0 a b β + τ * (a - 1))) + 4 * (ct (OR (gb sb) (ga sa) (off D sb sa)) * (V0 a b β + μ * (a - 1)))
      + 4 * ((a - 1) * (ct (OL (gb sb) (ga sa) (off D sb sa)) * ct (OL (gb sb) (ga sa) (off D sb sa)) - ct (OL (gb sb) (ga sa) (off D sb sa))))
      + 4 * ((a - 1) * (ct (OR (gb sb) (ga sa) (off D sb sa)) * ct (OR (gb sb) (ga sa) (off D sb sa)) - ct (OR (gb sb) (ga sa) (off D sb sa)))))
    {p1 s1 : Fin m} (hp : ga sa p1 = pl c 2) (lp : lf (LA D sa) p1 = 0) (hs1 : ga (fun s => 6 - sa s) s1 = pl (2 - c) 2) (ls : lf (LA (Stable.mir D) fun s => 6 - sa s) s1 = 0) :
    1000 * surplus D sb sa a b ≤ a ∧ 2 * RR D sb sa p1 = ct (OL (gb sb) (ga sa) (off D sb sa)) * ct (OL (gb sb) (ga sa) (off D sb sa)) - ct (OL (gb sb) (ga sa) (off D sb sa)) ∧
      2 * RR (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s1 = ct (OR (gb sb) (ga sa) (off D sb sa)) * ct (OR (gb sb) (ga sa) (off D sb sa)) - ct (OR (gb sb) (ga sa) (off D sb sa)) := by
  have hN := h.few.near
  have h' := h.mir
  obtain ⟨P, hP, hP4, hCP, hCP', ha, hL, hPP⟩ := z.sizes
  have hC := z.hC
  have hab := z.hab
  have PP := Int.mul_le_mul hP4 hP4 (by omega) (by omega)
  obtain ⟨s, s0, s2, s3, s4⟩ := influence (K := (2 * P).toNat) (L := L) (by omega) (by omega) a
  have eK : (((2 * P).toNat : Nat) : Int) = 2 * P := Int.toNat_of_nonneg (by omega)
  rw [eK] at s3 s4
  have fe := h.few_edges
  have e1 := mir_ctL hN
  have e2 := mir_gL hN
  have e3 := mir_surplus hN
  have ix := mir_index h.hc
  -- the first bound for the surplus
  have c1 := h.crude (by omega) (by omega) (by omega) s2 (by omega)
  have c2 := h'.crude (by omega) (by omega) (by omega) s2 (by omega)
  rw [e1, e2] at c2
  have hT := first_num (C := C) (P := P) (by omega) hCP' hP4 ha hL (by omega) fe.1 fe.2.1 fe.2.2 (Int.le_refl _) c1 c2 h0
  -- both sides
  have r1 := h.rough (by omega) (by omega) hab hP hP4 hC ha hCP hPP hT s2 hp lp
  have r2 := h'.rough (by omega) (by omega) hab hP hP4 hC ha hCP hPP (by rw [e3]; exact hT) s2 hs1 ls
  rw [e1, e2, mir_SXB hN (pl_lt _ _), mir_SXA hN (pl_lt _ _), ix.1, ix.2.1] at r2
  have k1 := h.rank hp lp
  have k2 := h'.rank hs1 ls
  rw [e1] at k2
  have rot := hN.surplus_rot h.hc
  have x1 := SXB_nonneg (D := D) (sb := sb) (sa := sa) a (pl c 2)
  have x2 := SXA_nonneg (D := D) (sb := sb) (sa := sa) b c
  have y1 := SQR_nonneg (D := D) (sb := sb) (sa := sa) c
  have y2 := SQR_nonneg (D := D) (sb := sb) (sa := sa) (pl c 1)
  have y3 := SQR_nonneg (D := D) (sb := sb) (sa := sa) (pl c 2)
  have y4 := SQL_nonneg (D := D) (sb := sb) (sa := sa) c
  have y5 := SQL_nonneg (D := D) (sb := sb) (sa := sa) (pl c 1)
  have y6 := SQL_nonneg (D := D) (sb := sb) (sa := sa) (pl c 2)
  exact second_num hP hC hCP' ha s0 s3 fe.1 (by omega) fe.2.1 (by omega) surplus_nonneg (su_nonneg fun _ => bi_nonneg _) (su_nonneg fun _ => bi_nonneg _) r1.1 r2.1 r1.2 r2.2 (by omega) h1 k1 k2
end
end BookCrossing.Stable
