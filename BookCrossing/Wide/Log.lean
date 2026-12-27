import BookCrossing.Wide.Loss
/-!
# The losses for a large number of wrong edges

The losses are paid for by the costs of the words, up to a term of the order `C ^ 2 S` for at most `C ≤ 2 ^ S` wrong edges (`over_log`, `loss_part`, `loss_one`). The vertices are divided according to the number of vertices before them, from `2 ^ j` to `2 ^ (j + 1)`.
At most one half of the costs of the words is needed to pay for all losses (`Close.half`), and the loss of a single edge is small (`Close.EL_ge`).
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {n : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool}
/-- one vertex with `l` vertices before it: the loss is at most `2 C ^ 2 / l` -/
theorem over_part {C l y e : Int} (hl : 0 ≤ l) (hy : 0 ≤ y) (b1 : y * e ≤ y * C) (b2 : y * e ≤ y * (C * l)) :
    l * pos (4 * (y * e) - 2 * (y * (y + 1) * l)) ≤ 2 * (C * C) ∧ (l = 0 → pos (4 * (y * e) - 2 * (y * (y + 1) * l)) = 0) ∧ (2 * C ≤ l → pos (4 * (y * e) - 2 * (y * (y + 1) * l)) = 0) := by
  have CC := mul_self_nonneg C
  have y1 := Int.mul_nonneg hy (by omega : 0 ≤ y + 1)
  refine ⟨?_, fun h0 => ?_, fun h2 => ?_⟩
  · unfold pos
    split
    · -- `4 l y C - 2 (l y) ^ 2 ≤ 2 C ^ 2`
      have p1 := Int.mul_le_mul_of_nonneg_left b1 hl
      have p2 := mul_self_nonneg (l * y - C)
      have p3 := Int.mul_nonneg (Int.mul_nonneg hl hl) hy
      grind
    · rw [Int.mul_zero]; omega
  · rw [h0, Int.mul_zero, Int.mul_zero] at b2
    unfold pos; rw [h0, Int.mul_zero]
    split <;> omega
  · unfold pos
    split
    · have p1 : 2 * (y * (2 * C)) ≤ 2 * (y * l) := by have := Int.mul_le_mul_of_nonneg_left h2 hy; omega
      have p2 : 0 ≤ y * y * l := Int.mul_nonneg (Int.mul_nonneg hy hy) hl
      grind
    · rfl
/-- a power of two between a number and its double -/
theorem few_pow (o : Ord J R) (hJ : ∀ w, J w < 3) (j : Nat) : (su fun w => bi (decide (lf R w ≤ (2 ^ (j + 1) : Nat)))) ≤ 15 * (2 ^ j : Nat) := by
  have k := few_before o hJ (C := ((2 ^ (j + 1) : Nat) : Int)) (Int.natCast_nonneg _)
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
  rw [h2] at k ⊢
  omega
/-- the vertices with at most `2 ^ j` vertices before them -/
theorem dyadic (o : Ord J R) (hJ : ∀ w, J w < 3) {G : Fin n → Int} {K : Int} (hK : 0 ≤ K) (hG : ∀ w, 0 ≤ G w) (h : ∀ w, lf R w * G w ≤ K) (h0 : ∀ w, lf R w = 0 → G w = 0) :
    ∀ j : Nat, (su fun w => bi (decide (lf R w ≤ (2 ^ j : Nat))) * G w) ≤ 15 * K * (j + 1 : Nat)
  | 0 => by
    have k := few_before o hJ (C := 1) (by decide)
    have e : (su fun w => bi (decide (lf R w ≤ (2 ^ 0 : Nat))) * G w) ≤ su fun w => bi (decide (lf R w ≤ 1)) * K := su_le fun w => bi_mul_le fun g => by
      have g : lf R w ≤ 1 := of_decide_eq_true g
      have l0 := lf_nonneg (R := R) w
      have := h w
      rcases (by omega : lf R w = 0 ∨ lf R w = 1) with r | r
      · rw [h0 w r]; exact hK
      · rw [r] at this; omega
    rw [su_smul'] at e
    have := Int.mul_le_mul_of_nonneg_right k hK
    show _ ≤ 15 * K * (0 + 1 : Nat)
    omega
  | j + 1 => by
    have ih := dyadic o hJ hK hG h h0 j
    have P1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have P2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
    have k := few_pow o hJ j
    -- the vertices between
    have e1 : (su fun w => bi (decide (lf R w ≤ (2 ^ (j + 1) : Nat))) * G w) = (su fun w => bi (decide (lf R w ≤ (2 ^ j : Nat))) * G w) + su fun w => bi (decide (lf R w ≤ (2 ^ (j + 1) : Nat)) && !decide (lf R w ≤ (2 ^ j : Nat))) * G w := by
      rw [← su_add]
      refine su_congr fun w => ?_
      rw [← Int.add_mul]
      refine congrArg (· * G w) ?_
      by_cases g : lf R w ≤ (2 ^ j : Nat)
      · rw [decide_eq_true g, decide_eq_true (by omega : lf R w ≤ (2 ^ (j + 1) : Nat))]; decide
      · rw [decide_eq_false g]; cases decide (lf R w ≤ (2 ^ (j + 1) : Nat)) <;> decide
    have e2 : ((2 ^ j : Nat) : Int) * (su fun w => bi (decide (lf R w ≤ (2 ^ (j + 1) : Nat)) && !decide (lf R w ≤ (2 ^ j : Nat))) * G w) ≤ su fun w => bi (decide (lf R w ≤ (2 ^ (j + 1) : Nat))) * K := by
      rw [← su_smul]
      refine su_le fun w => ?_
      cases g1 : decide (lf R w ≤ (2 ^ (j + 1) : Nat))
      · rw [Bool.false_and, bi_false rfl, Int.zero_mul, Int.mul_zero, Int.zero_mul]; exact Int.le_refl _
      · cases g2 : decide (lf R w ≤ (2 ^ j : Nat))
        · have g3 := of_decide_eq_false g2
          have := Int.mul_le_mul_of_nonneg_right (by omega : ((2 ^ j : Nat) : Int) ≤ lf R w) (hG w)
          have := h w
          rw [Bool.true_and, Bool.not_false, bi_true rfl, Int.one_mul, Int.one_mul]
          omega
        · rw [Bool.not_true, Bool.and_false, bi_false rfl, Int.zero_mul, Int.mul_zero, bi_true rfl, Int.one_mul]; exact hK
    rw [su_smul'] at e2
    have e3 : (su fun w => bi (decide (lf R w ≤ (2 ^ (j + 1) : Nat)) && !decide (lf R w ≤ (2 ^ j : Nat))) * G w) ≤ 15 * K := by
      have k2 := Int.mul_le_mul_of_nonneg_right k hK
      refine Int.le_of_mul_le_mul_left (a := ((2 ^ j : Nat) : Int)) ?_ (by omega)
      have e : ((2 ^ j : Nat) : Int) * (15 * K) = 15 * (2 ^ j : Nat) * K := by grind
      omega
    rw [e1]
    have e4 : 15 * K * ((j + 1 + 1 : Nat) : Int) = 15 * K * ((j + 1 : Nat) : Int) + 15 * K := by
      rw [Int.natCast_add (j + 1) 1, Int.mul_add]; omega
    omega
/-- **The error** is of the order `C ^ 2 S` if there are at most `C ≤ 2 ^ S` wrong edges. -/
theorem over_log (o : Ord J R) (hJ : ∀ w, J w < 3) {E Y : Fin n → Int} (hE : ∀ v, 0 ≤ E v) (hY : ∀ v, 0 ≤ Y v) {C : Int} {S : Nat} (hC : su E ≤ C) (hCS : C ≤ (2 ^ S : Nat)) :
    over R E Y ≤ 30 * (C * C * (S + 2 : Nat)) := by
  have C0 : 0 ≤ C := Int.le_trans (su_nonneg hE) hC
  have CC := mul_self_nonneg C
  let T : Fin n → Int := fun w => 4 * (Y w * su fun v => bi (R v w) * E v) - 2 * (Y w * (Y w + 1) * lf R w)
  have part : ∀ w, lf R w * pos (T w) ≤ 2 * (C * C) ∧ (lf R w = 0 → pos (T w) = 0) ∧ (2 * C ≤ lf R w → pos (T w) = 0) := fun w => by
    have a1 : (su fun v => bi (R v w) * E v) ≤ C := Int.le_trans (su_le fun v => by have := Int.mul_le_mul_of_nonneg_right (bi_01 (R v w)).2 (hE v); omega) hC
    have a2 : (su fun v => bi (R v w) * E v) ≤ C * lf R w := by
      unfold lf
      rw [← su_smul]
      refine su_le fun v => ?_
      rw [Int.mul_comm C]
      exact bi_mul_le fun _ => Int.le_trans (su_ge hE v) hC
    exact over_part (lf_nonneg w) (hY w) (Int.mul_le_mul_of_nonneg_left a1 (hY w)) (Int.mul_le_mul_of_nonneg_left a2 (hY w))
  have k := dyadic o hJ (G := fun w => pos (T w)) (K := 2 * (C * C)) (by omega) (fun w => pos_nonneg _) (fun w => (part w).1) (fun w => (part w).2.1) (S + 1)
  have e : over R E Y ≤ su fun w => bi (decide (lf R w ≤ (2 ^ (S + 1) : Nat))) * pos (T w) := by
    unfold over
    refine su_le fun w => ?_
    have e : (su fun v => bi (R v w) * (4 * (E v * Y w) - 2 * (Y w * (Y w + 1)))) = T w := by
      show _ = 4 * (Y w * su fun v => bi (R v w) * E v) - 2 * (Y w * (Y w + 1) * lf R w)
      unfold lf
      rw [← su_smul, ← su_smul, ← su_smul, ← su_smul, ← su_sub]
      exact su_congr fun v => by grind
    rw [e]
    have P2 : 2 ^ (S + 1) = 2 * 2 ^ S := by rw [Nat.pow_succ]; omega
    by_cases g : lf R w ≤ (2 ^ (S + 1) : Nat)
    · rw [bi_true (decide_eq_true g), Int.one_mul]; exact le_pos _
    · rw [bi_false (decide_eq_false g), Int.zero_mul]
      have := (part w).2.2 (by omega)
      have := le_pos (T w)
      omega
  have e4 : 15 * (2 * (C * C)) * ((S + 1 + 1 : Nat) : Int) = 30 * (C * C * ((S + 2 : Nat) : Int)) := by
    rw [show S + 1 + 1 = S + 2 from rfl]; grind
  omega
/-- the losses of at most `C` edges, if every loss costs something for all vertices before -/
theorem loss_part (o : Ord J R) (hJ : ∀ w, J w < 3) {E Y : Fin n → Int} (hE : ∀ v, 0 ≤ E v) (hY : ∀ v, 0 ≤ Y v) {C : Int} {S : Nat} (hC : su E ≤ C) (hS : 1 ≤ S) (hCS : C ≤ (2 ^ S : Nat)) :
    16 * (su fun v => E v * su fun w => bi (R v w) * Y w) ≤ (su fun v => su fun w => bi (R v w) * (2 * (Y w * (Y w + 1)))) + 2400 * (C * C * S) := by
  have P2 : 2 ^ (S + 2) = 4 * 2 ^ S := by rw [Nat.pow_add]; omega
  have k := over_log o hJ (E := fun v => 4 * E v) (Y := Y) (fun v => by have := hE v; omega) hY (C := 4 * C) (S := S + 2) (by rw [su_smul]; omega) (by omega)
  have e : over R (fun v => 4 * E v) Y = 16 * (su fun v => E v * su fun w => bi (R v w) * Y w) - su fun v => su fun w => bi (R v w) * (2 * (Y w * (Y w + 1))) := by
    unfold over
    rw [su_comm fun w v => bi (R v w) * (4 * (4 * E v * Y w) - 2 * (Y w * (Y w + 1))), ← su_smul, ← su_sub]
    refine su_congr fun v => ?_
    rw [← su_smul, ← su_smul, ← su_sub]
    exact su_congr fun w => by grind
  have e2 : 4 * C * (4 * C) * ((S + 2 + 2 : Nat) : Int) ≤ 80 * (C * C * S) := by
    have CC := mul_self_nonneg C
    have p := Int.mul_le_mul_of_nonneg_left (by omega : ((S + 2 + 2 : Nat) : Int) ≤ 5 * S) (by omega : 0 ≤ 16 * (C * C))
    grind
  rw [e] at k
  omega
/-- the loss of a single edge -/
theorem loss_one (o : Ord J R) (hJ : ∀ w, J w < 3) {Y : Fin n → Int} (hY : ∀ v, 0 ≤ Y v) (q : Fin n) {K : Int} {S : Nat} (hK : 0 ≤ K) (hS : 1 ≤ S) (hKS : K ≤ (2 ^ S : Nat)) :
    16 * (K * su fun w => bi (R q w) * Y w) ≤ (su fun v => su fun w => bi (R v w) * (2 * (Y w * (Y w + 1)))) + 2400 * (K * K * S) := by
  have k := loss_part o hJ (E := fun v => bi (decide (q = v)) * K) (Y := Y) (fun v => Int.mul_nonneg (bi_nonneg _) (by omega)) hY (C := K) (by rw [su_smul', su_eq1]; omega) hS hKS
  have e : (su fun v => bi (decide (q = v)) * K * su fun w => bi (R v w) * Y w) = K * su fun w => bi (R q w) * Y w := by
    rw [← su_eq q fun v => K * su fun w => bi (R v w) * Y w]
    exact su_congr fun v => Int.mul_assoc _ _ _
  rwa [e] at k
end

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- **The value of an edge with `f = 2`** is at least `GL`, up to a small loss. -/
theorem Close.EL_ge (h : Close L a b D sb sa) (q : Fin n) (p : Fin m) {K : Int} {S : Nat} (hK : 0 ≤ K) (hS : 1 ≤ S) (hKS : K ≤ (2 ^ S : Nat)) :
    16 * (K * GL a b D sb sa q p) ≤ 16 * (K * EL D sb sa q p) + surplus D sb sa a b + 4800 * (K * K * S) := by
  have w := h.words_pay
  have t := T_le (D := D) (sb := sb) (sa := sa) (a := a) (b := b)
  have k1 := loss_one (ord_b (D := D) h.rb) (gb_lt sb) (Y := lamP a D sb sa) (fun _ => pos_nonneg _) q hK hS hKS
  have k2 := loss_one (ord_a (D := D) h.ra) h.ga_lt (Y := sigP b D sb sa) (fun _ => pos_nonneg _) p hK hS hKS
  have e := Int.mul_le_mul_of_nonneg_left (h.GL_le q p) (by omega : 0 ≤ K)
  rw [Int.mul_add, Int.mul_add] at e
  omega
/-- **The number of crossings with one half of the surplus.** At most one half of the costs of the words is needed to pay for the losses, up to a term of the order `R ^ 2 S`. The last term on the left side belongs to the pairs of vertices in the wrong order. -/
theorem Close.half (h : Close L a b D sb sa) {R : Int} {S : Nat} (hM : MM D sb sa ≤ R) (hS : 1 ≤ S) (hRS : R ≤ (2 ^ S : Nat)) :
    2 * (tri a (3 * a - m) * tri b (3 * b - n)) + 8 * (su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * GL a b D sb sa q p) + 8 * (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * GR a b D sb sa q p)
      + surplus D sb sa a b + 8 * (su fun q => su fun p => bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p) ≤
      8 * crossings D + 8 * Q4 (fun v w s t => bi (DX D sb sa v s w t)) + 2 * ((sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n))) + 4800 * (R * R * S) := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have k := h.parts
  have w := h.words_pay
  have t := T_le (D := D) (sb := sb) (sa := sa) (a := a) (b := b)
  have cM := ct_types (D := D) (sb := sb) (sa := sa)
  have cL := ct_nonneg (OL (gb sb) (ga sa) (off D sb sa))
  have cR := ct_nonneg (OR (gb sb) (ga sa) (off D sb sa))
  have l1 := loss_part ob (gb_lt sb) (E := eb (OL (gb sb) (ga sa) (off D sb sa))) (Y := lamP a D sb sa) (eb_nonneg _) (fun _ => pos_nonneg _) (C := R) (by show ct _ ≤ R; omega) hS hRS
  have l2 := loss_part ob.rev (gb_lt sb) (E := eb (OR (gb sb) (ga sa) (off D sb sa))) (Y := rhoP a D sb sa) (eb_nonneg _) (fun _ => pos_nonneg _) (C := R) (by show ct _ ≤ R; omega) hS hRS
  have l3 := loss_part oa h.ga_lt (E := ea (OL (gb sb) (ga sa) (off D sb sa))) (Y := sigP b D sb sa) (ea_nonneg _) (fun _ => pos_nonneg _) (C := R) (by rw [ea_eb]; show ct _ ≤ R; omega) hS hRS
  have l4 := loss_part oa.rev h.ga_lt (E := ea (OR (gb sb) (ga sa) (off D sb sa))) (Y := muP b D sb sa) (ea_nonneg _) (fun _ => pos_nonneg _) (C := R) (by rw [ea_eb]; show ct _ ≤ R; omega) hS hRS
  have s1 := ends_sum (OL (gb sb) (ga sa) (off D sb sa)) _ _ _ _ h.GL_le
  have s2 := ends_sum (OR (gb sb) (ga sa) (off D sb sa)) _ _ _ _ h.GR_le
  have d1 := side_nonneg (D := D) (sb := sb) (sa := sa) (OL (gb sb) (ga sa) (off D sb sa))
  have d2 := side_nonneg (D := D) (sb := sb) (sa := sa) (OR (gb sb) (ga sa) (off D sb sa))
  have d3 := q4_nonneg (F := fun v w s t => DP D sb sa v s w t)
  unfold gL gR at k
  omega
end
end BookCrossing.Stable
