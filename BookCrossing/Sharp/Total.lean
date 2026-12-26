import BookCrossing.Sharp.Edge
/-!
# The number of crossings in terms of the wrong edges between opposite groups
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem drop_two {x y z r : Int} (h : x + y + z ≤ r) (hy : 0 ≤ y) (hz : 0 ≤ z) : x ≤ r := by omega
theorem drop_first {e1 e2 x y z r : Int} (g : z = x + y) (h1 : 0 ≤ e1) (h2 : 0 ≤ e2) (h : e1 + e2 + x + y ≤ r) : z ≤ r := by omega
/-- the main terms -/
theorem total_num {c nb na pb pa SB SA Q P NX B e2 h2 Ta Tb R : Int}
    (h1 : 2 * SB + 2 * SA + 4 * Q + B ≤ 4 * c + 4 * (nb * na) + 4 * NX) (h2' : nb * (2 * Ta) + pb ≤ 2 * SB) (h3 : na * (2 * Tb) + pa ≤ 2 * SA)
    (h4 : P ≤ pb + pa + 4 * Q + R) (h8 : 2 * nb = Tb + h2) (h9 : 2 * na = Ta + e2) : Ta * Tb + P + B ≤ 4 * c + R + 4 * NX + e2 * h2 := by
  have r1 : nb * (2 * Ta) = 2 * nb * Ta := by grind
  have r2 : na * (2 * Tb) = 2 * na * Tb := by grind
  have r3 : 4 * (nb * na) = 2 * nb * (2 * na) := by grind
  rw [r1, h8] at h2'
  rw [r2, h9] at h3
  rw [r3, h8, h9] at h1
  have r4 : (Tb + h2) * Ta + (Ta + e2) * Tb - (Tb + h2) * (Ta + e2) = Ta * Tb - e2 * h2 := by grind
  omega

section
variable {n m : Nat}
/-- the wrong edges of one type: some special ones, and the other ones with a larger value -/
theorem split_two (O S : Fin n → Fin m → Bool) (V : Fin n → Fin m → Int) (V0 δ : Int) (h : ∀ q p, O q p = true → (S q p = true ∧ V0 ≤ V q p) ∨ δ ≤ V q p) :
    ∃ O0 O1 : Fin n → Fin m → Bool, (∀ q p, bi (O q p) = bi (O0 q p) + bi (O1 q p)) ∧ (∀ q p, O0 q p = true → O q p = true ∧ S q p = true ∧ V0 ≤ V q p) ∧
      V0 * ct O0 + δ * ct O1 ≤ su fun q => su fun p => bi (O q p) * V q p := by
  refine ⟨fun q p => O q p && (S q p && decide (V0 ≤ V q p)), fun q p => O q p && !(S q p && decide (V0 ≤ V q p)), fun q p => ?_, fun q p r => ?_, ?_⟩
  · dsimp only
    cases O q p <;> cases (S q p && decide (V0 ≤ V q p)) <;> rfl
  · have r1 := Bool.and_eq_true_iff.1 r
    have r2 := Bool.and_eq_true_iff.1 r1.2
    exact ⟨r1.1, r2.1, of_decide_eq_true r2.2⟩
  · unfold ct
    rw [← su_smul V0, ← su_smul δ, ← su_add]
    refine su_le fun q => ?_
    rw [← su_smul V0, ← su_smul δ, ← su_add]
    refine su_le fun p => ?_
    have k := h q p
    dsimp only
    cases e : O q p
    · simp only [Bool.false_and, bi_false (p := false) rfl]; omega
    · have k := k e
      cases e1 : (S q p && decide (V0 ≤ V q p))
      · simp only [Bool.true_and, Bool.not_false, bi_false (p := false) rfl, bi_true (p := true) rfl]
        rcases k with k | k
        · rw [k.1, decide_eq_true k.2] at e1; exact Bool.noConfusion e1
        · omega
      · have g := of_decide_eq_true (Bool.and_eq_true_iff.1 e1).2
        simp only [Bool.true_and, Bool.not_true, bi_false (p := false) rfl, bi_true (p := true) rfl]; omega
theorem ct_zero {O : Fin n → Fin m → Bool} (h : ct O = 0) (q : Fin n) (p : Fin m) : O q p = false := by
  cases r : O q p
  · rfl
  · exfalso
    have := su_ge2 (F := fun q p => bi (O q p)) (fun _ _ => bi_nonneg _) q p
    rw [r] at this
    unfold ct at h
    rw [h] at this
    exact absurd this (by decide)
end

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
theorem sqd_two {n : Nat} {J : Fin n → Nat} (hJ : ∀ w, J w < 3) {b : Nat} (h : excess J b = 0) (hn : 3 * b ≤ n + 2) : 0 ≤ sqd J b - (3 * b - n) ∧ sqd J b - (3 * b - n) ≤ 2 := by
  have s := dev_sum hJ b
  have h0 := dev_neg h (by decide : 0 < 3)
  have h1 := dev_neg h (by decide : 1 < 3)
  have h2 := dev_neg h (by decide : 2 < 3)
  unfold sqd
  rcases (by omega : dev J b 0 = 0 ∨ dev J b 0 = -1 ∨ dev J b 0 = -2) with r0 | r0 | r0 <;> rcases (by omega : dev J b 1 = 0 ∨ dev J b 1 = -1 ∨ dev J b 1 = -2) with r1 | r1 | r1 <;>
    rcases (by omega : dev J b 2 = 0 ∨ dev J b 2 = -1 ∨ dev J b 2 = -2) with r2 | r2 | r2 <;> rw [r0, r1, r2] at s <;> rw [r0, r1, r2] <;> first | (exfalso; omega) | (constructor <;> omega)

/-- every pair of wrong edges needs at most one correction term -/
theorem dx_le : Q4 (fun v w s t => bi (DX D sb sa v s w t)) ≤ MM D sb sa * MM D sb sa := by
  refine Int.le_trans ?_ (Int.le_of_eq (q4_pair fun v s => bi (OP D sb sa v s)))
  refine su_le fun v => su_le fun w => su_le fun s => su_le fun t => ?_
  show bi (DX D sb sa v s w t) ≤ bi (OP D sb sa v s) * bi (OP D sb sa w t)
  rw [← bi_and]
  exact bi_le fun r => by rw [(dx_op r).1, (dx_op r).2.1]; rfl

/-- **The number of crossings if there are few wrong edges**, up to a constant. -/
theorem NearAny.total_few (h : NearAny L a b D sb sa) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0) {C : Int} (hM : MM D sb sa ≤ C) (hI : ∀ q p, IV D sb sa q p = false) :
    tri a (3 * a - m) * tri b (3 * b - n) + (4 * (su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * GL a b D sb sa q p) + 4 * (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * GR a b D sb sa q p)) ≤
      4 * crossings D + (24 * ((2 * C + 1) * (C * C)) + 4 * (C * C) + 4) := by
  have c1 := collectX h.rb h.ra h.obb h.oaa h.oba h.oab
  have c2 := h.combine_few hX hY hM hI
  have k := total_num (B := 0) (by rw [Int.add_zero]; exact c1) h.words_b_exact h.words_a_exact c2 (pairs_eq (ord_b (D := D) h.rb) (gb_lt sb)) (pairs_eq (ord_a (D := D) h.ra) h.ga_lt)
  have e := sqd_two h.ga_lt hX hm2
  have f := sqd_two (gb_lt sb) hY hn2
  have g : (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) ≤ 2 * 2 := Int.mul_le_mul e.2 f.2 f.1 (by omega)
  have M0 : 0 ≤ MM D sb sa := su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
  have d1 := dx_le (D := D) (sb := sb) (sa := sa)
  have d2 := Int.mul_le_mul hM hM M0 (by omega)
  omega

/-- **The number of crossings**, exactly. -/
theorem NearAny.total_exact (h : NearAny L a b D sb sa) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (hL : 1000 ≤ L) (ha : 1000 ≤ a) (hb : 1000 ≤ b) :
    tri a (3 * a - m) * tri b (3 * b - n) + ((su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * VL a b D sb sa q p) + (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * VR a b D sb sa q p)) +
      2 * Q4 (fun v w s t => bi (DP D sb sa v s w t)) ≤
      4 * crossings D + 4 * Q4 (fun v w s t => bi (DX D sb sa v s w t)) + (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) := by
  have c1 := collectN h.rb h.ra h.obb h.oaa h.oba h.oab
  have c2 := h.combine_exact hm hn hL ha hb
  have s1 : 0 ≤ Q4 fun v w s t => bi (SR D sb sa v w s t) := su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
  have s2 : 0 ≤ Q4 fun v w s t => bi (SL D sb sa v w s t) := su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
  have e1 : 0 ≤ su fun v => su fun w => bi (LB D sb v w) * (2 * (pos (dev (ga sa) a (pl (gb sb v) 1)) * (pos (dev (ga sa) a (pl (gb sb v) 1)) + 1))) :=
    su_nonneg fun v => su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (by have := mul_succ_nonneg (pos (dev (ga sa) a (pl (gb sb v) 1))); omega)
  have e2 : 0 ≤ su fun s => su fun t => bi (LA D sa s t) * (2 * (pos (dev (gb sb) b (pl (ga sa s) 2)) * (pos (dev (gb sb) b (pl (ga sa s) 2)) + 1))) :=
    su_nonneg fun s => su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (by have := mul_succ_nonneg (pos (dev (gb sb) b (pl (ga sa s) 2))); omega)
  have k := total_num (R := 0) (P := (su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * VL a b D sb sa q p) + (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * VR a b D sb sa q p))
    (B := 2 * Q4 (fun v w s t => bi (DP D sb sa v s w t))) (drop_two c1 (by omega) (by omega)) h.words_b_exact h.words_a_exact (by rw [Int.add_zero]; exact drop_first (by omega) e1 e2 c2) (pairs_eq (ord_b (D := D) h.rb) (gb_lt sb)) (pairs_eq (ord_a (D := D) h.ra) h.ga_lt)
  omega
end
end BookCrossing.Stable
