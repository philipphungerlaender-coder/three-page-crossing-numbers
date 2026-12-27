import BookCrossing.Wide.Sharp
/-!
# The number of wrong edges between opposite groups is at most a constant times `n / m`

`Close.total_inv` and `Close.total_sharp`: two lower bounds for the number of crossings of a drawing close to the construction, without a condition for the quotient of `m` and `n`.
If the drawing is at least as good as the construction, then it has at most `5000 b / a` wrong edges between opposite groups (`Close.wide_count`).
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- what the pairs of vertices of the first part cost if a group of the second part is too large -/
def AY (b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Int :=
  su fun s => su fun t => bi (LA D sa s t) * (2 * (pos (dev (gb sb) b (pl (ga sa s) 2)) * (pos (dev (gb sb) b (pl (ga sa s) 2)) + 1)))
theorem Close.base (h : Close L a b D sb sa) : tri a (3 * a - m) * tri b (3 * b - n) + (PB a D sb sa + PA b D sb sa + 4 * Q4 (NQ D sb sa)) ≤
    4 * crossings D + 4 * Q4 (fun v w s t => bi (DX D sb sa v s w t)) + (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have c1 := collect_le h.rb h.ra h.obb h.oaa h.oba h.oab
  have w1 := words_b_le (sb := sb) h.ga_lt ob a
  have w2 := words_a_le (sb := sb) h.ga_lt oa b
  have h8 : 2 * NB D sb = tri b (3 * b - n) + (sqd (gb sb) b - (3 * b - n)) := pairs_eq ob (gb_lt sb)
  have h9 : 2 * NA D sa = tri a (3 * a - m) + (sqd (ga sa) a - (3 * a - m)) := pairs_eq oa h.ga_lt
  have r1 : ∀ Ta Tb nb na h2 g2 : Int, 2 * nb = Tb + h2 → 2 * na = Ta + g2 → nb * (2 * Ta) + na * (2 * Tb) - 4 * (nb * na) = Ta * Tb - g2 * h2 := by
    intro Ta Tb nb na h2 g2 e1 e2
    have e3 : nb * (2 * Ta) = 2 * nb * Ta := by grind
    have e4 : na * (2 * Tb) = 2 * na * Tb := by grind
    have e5 : 4 * (nb * na) = 2 * nb * (2 * na) := by grind
    rw [e3, e4, e5, e1, e2]; grind
  have r2 := r1 _ _ _ _ _ _ h8 h9
  omega
theorem Close.swap_pos (h : Close L a b D sb sa) (hL : 1000 ≤ L) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (ha : 100 ≤ a) (hb : 100 ≤ b) :
    0 ≤ su fun q => su fun p => bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p :=
  su_nonneg fun q => su_nonneg fun p => bi_mul_nonneg fun r => by
    have k := h.swap hm hn hL ha hb q p r
    have := Int.mul_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg b)
    omega
/-- a lower bound for the number of crossings, with values of single edges -/
theorem Close.total_inv (h : Close L a b D sb sa) (hL : 1000 ≤ L) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (ha : 100 ≤ a) (hb : 100 ≤ b) :
    tri a (3 * a - m) * tri b (3 * b - n) + AY b D sb sa + (su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * VL a b D sb sa q p) +
      (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * VR a b D sb sa q p) ≤
      4 * crossings D + 4 * Q4 (fun v w s t => bi (DX D sb sa v s w t)) + (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) := by
  have k := h.base
  have c := h.combine_inv
  have t := h.swap_pos hL hm hn ha hb
  have x : 0 ≤ su fun v => su fun w => bi (LB D sb v w) * (2 * (pos (dev (ga sa) a (pl (gb sb v) 1)) * (pos (dev (ga sa) a (pl (gb sb v) 1)) + 1))) :=
    su_nonneg fun _ => su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (Int.mul_nonneg (by decide) (mul_succ_nonneg _))
  unfold AY
  omega
/-- four times the cost of the pairs of vertices of different parts in the wrong order -/
def JV (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Int := 4 * su fun q => su fun p => bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p
/-- the same with smaller losses in the first part and with the cost of the pairs in the wrong order -/
theorem Close.total_sharp (h : Close L a b D sb sa) :
    tri a (3 * a - m) * tri b (3 * b - n) + JV D sb sa + AY b D sb sa + (su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * (VL a b D sb sa q p + 4 * (rg (LA D sa) p * lf (LB D sb) q))) +
      (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * (VR a b D sb sa q p + 4 * (lf (LA D sa) p * rg (LB D sb) q))) ≤
      4 * crossings D + 4 * Q4 (fun v w s t => bi (DX D sb sa v s w t)) + (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) + OA b D sb sa := by
  have k := h.base
  have c := h.combine_sharp
  have x : 0 ≤ su fun v => su fun w => bi (LB D sb v w) * (2 * (pos (dev (ga sa) a (pl (gb sb v) 1)) * (pos (dev (ga sa) a (pl (gb sb v) 1)) + 1))) :=
    su_nonneg fun _ => su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (Int.mul_nonneg (by decide) (mul_succ_nonneg _))
  unfold AY JV
  omega
end

/-! ## Counting edges near the first vertices of the groups -/
section
variable {n m : Nat} {J : Fin n → Nat} {I : Fin m → Nat} {Rb : Fin n → Fin n → Bool} {Ra : Fin m → Fin m → Bool}
/-- edges at the first vertices of the groups of the first part -/
def nearA (Ra : Fin m → Fin m → Bool) (O : Fin n → Fin m → Bool) (q : Fin n) (p : Fin m) : Bool := O q p && decide (lf Ra p ≤ 6)
theorem near_count (hb : Ord J Rb) (ha : Ord I Ra) (hI : ∀ p, I p < 3) (O : Fin n → Fin m → Bool) (cb : Nat → Nat) (hO : ∀ q p, O q p = true → J q = cb (I p)) (θ : Int) :
    2 * θ * ct (nearA Ra O) ≤ (su fun q => su fun p => bi (nearA Ra O q p) * (2 * lf Rb q + 1)) + 39 * (θ * θ) := by
  have e1 : ct (nearA Ra O) = su (ea (nearA Ra O)) := (su_comm fun q p => bi (nearA Ra O q p))
  rw [e1, su_comm fun q p => bi (nearA Ra O q p) * (2 * lf Rb q + 1)]
  have f := few_before ha hI (by decide : (0 : Int) ≤ 6)
  have k : (su fun p => 2 * θ * ea (nearA Ra O) p) ≤ su fun p => (su fun q => bi (nearA Ra O q p) * (2 * lf Rb q + 1)) + bi (decide (lf Ra p ≤ 6)) * (θ * θ) := by
    refine su_le fun p => ?_
    have r := hb.rank (fun q => nearA Ra O q p) (cb (I p)) fun q e => hO q p (Bool.and_eq_true_iff.1 e).1
    have r : ea (nearA Ra O) p * ea (nearA Ra O) p ≤ su fun q => bi (nearA Ra O q p) * (2 * lf Rb q + 1) := r
    by_cases g : lf Ra p ≤ 6
    · rw [decide_eq_true g, bi_true (p := true) rfl]
      have := mul_self_nonneg (ea (nearA Ra O) p - θ)
      grind
    · have z : ea (nearA Ra O) p = 0 := su_zero fun q => bi_false (by unfold nearA; rw [decide_eq_false g, Bool.and_false])
      rw [z] at r ⊢
      rw [decide_eq_false g, bi_false (p := false) rfl]; omega
  rw [su_smul, su_add, su_smul'] at k
  have := Int.mul_le_mul_of_nonneg_right f (mul_self_nonneg θ)
  omega
/-- the other edges have a large weight -/
theorem far_weight (O : Fin n → Fin m → Bool) {A B : Int} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A * ((su fun q => su fun p => bi (nearA Ra O q p) * (2 * lf Rb q + 1)) - ct (nearA Ra O)) + 7 * B * (ct O - ct (nearA Ra O)) ≤
      su fun q => su fun p => bi (O q p) * (2 * A * lf Rb q + B * lf Ra p) := by
  unfold ct
  rw [← su_sub, ← su_sub, ← su_smul, ← su_smul, ← su_add]
  refine su_le fun q => ?_
  rw [← su_sub, ← su_sub, ← su_smul, ← su_smul, ← su_add]
  refine su_le fun p => ?_
  unfold nearA
  have l0 := lf_nonneg (R := Rb) q
  have l1 := lf_nonneg (R := Ra) p
  cases O q p
  · simp only [Bool.false_and, bi_false (p := false) rfl]; omega
  · by_cases g : lf Ra p ≤ 6
    · rw [decide_eq_true g]
      simp only [Bool.and_true, bi_true (p := true) rfl]
      have := Int.mul_nonneg hB l1
      grind
    · rw [decide_eq_false g]
      simp only [Bool.and_false, bi_false (p := false) rfl, bi_true (p := true) rfl]
      have := Int.mul_nonneg hA l0
      have := Int.mul_le_mul_of_nonneg_left (by omega : 7 ≤ lf Ra p) hB
      grind
end

/-! ## The bound -/
/-- the numbers for the bound; `u = a Y`, `M1` and `M2` are the numbers of the edges at the first vertices of the groups of the first part and of the other ones -/
theorem count_num {a b L Y M M1 M2 W1 W2 AY sq θ : Int} (ha : 1000 ≤ a) (hab : a ≤ b) (hL : 1000000 ≤ L) (hY : 0 ≤ Y) (hM : M = M1 + M2) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (h1 : AY + W1 + W2 ≤ (5 * (a + b) + 20 * (a * Y)) * M + 4 * (M * M) + sq) (h2 : L * (M * M) ≤ 12 * (W1 + a * M)) (h3 : 2 * (a * Y * (a * Y)) ≤ 9 * AY) (h4 : sq ≤ 2 * (3 * ((Y + 2) * (Y + 2))))
    (h5 : a * (2 * θ * M1 - 78 * (θ * θ) - M1) + 21 * b * M2 ≤ W2) (h6 : 7 * b ≤ a * θ) (h7 : a * θ ≤ 8 * b) : a * M ≤ 5000 * b := by
  have M0 : 0 ≤ M := by omega
  have MM := mul_self_nonneg M
  have YY := mul_self_nonneg Y
  have q1 := Int.le_trans (Int.mul_le_mul_of_nonneg_right hL MM) h2
  -- the terms with `Y`
  have q2 : 180 * (a * Y * M) ≤ a * Y * (a * Y) + 8100 * (M * M) := by
    have := mul_self_nonneg (a * Y - 90 * M); grind
  have q3 : 1000000 * (Y * Y) ≤ a * Y * (a * Y) := by
    have k := Int.mul_le_mul_of_nonneg_right ha hY
    have k0 := Int.mul_le_mul k k (by omega) (by omega)
    grind
  have q4 : sq ≤ 12 * (Y * Y) + 48 := by
    have := mul_self_nonneg (Y - 2); grind
  have q5 : (5 * (a + b) + 20 * (a * Y)) * M = 5 * (a * M) + 5 * (b * M) + 20 * (a * Y * M) := by grind
  have q6 : a * M ≤ b * M := Int.mul_le_mul_of_nonneg_right hab M0
  rw [q5] at h1
  have w2 : W2 ≤ 11 * (b * M) + 48 := by omega
  -- the edges at the first vertices
  have t0 : 0 ≤ θ := by
    rcases (by omega : 0 ≤ θ ∨ θ ≤ -1) with g | g
    · exact g
    · have := Int.mul_le_mul_of_nonneg_left g (by omega : 0 ≤ a); omega
  have r1 := Int.mul_le_mul_of_nonneg_right h6 hM1
  have r2 := Int.mul_le_mul_of_nonneg_right h7 t0
  have r3 := Int.mul_le_mul_of_nonneg_right hab hM1
  have r4 : a * (2 * θ * M1 - 78 * (θ * θ) - M1) = 2 * (a * θ * M1) - 78 * (a * θ * θ) - a * M1 := by grind
  have r5 : 7 * b * M1 = 7 * (b * M1) := Int.mul_assoc _ _ _
  have r6 : 21 * b * M2 = 21 * (b * M2) := Int.mul_assoc _ _ _
  have r7 : 8 * b * θ = 8 * (b * θ) := Int.mul_assoc _ _ _
  have r8 : b * M = b * M1 + b * M2 := by rw [hM, Int.mul_add]
  have r9 := Int.mul_nonneg (by omega : 0 ≤ b) hM2
  rw [r4, r6] at h5
  have r10 : b * (2 * M) ≤ b * (624 * θ + 1) := by
    have : b * (624 * θ + 1) = 624 * (b * θ) + b := by grind
    have : b * (2 * M) = 2 * (b * M) := by grind
    omega
  have r11 := Int.le_of_mul_le_mul_left r10 (by omega)
  have r12 := Int.mul_le_mul_of_nonneg_left (by omega : M ≤ 312 * θ + 1) (by omega : 0 ≤ a)
  have r13 : a * (312 * θ + 1) = 312 * (a * θ) + a := by grind
  omega

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- a bound for the error because of groups of a wrong size -/
theorem Close.sq_wide (h : Close L a b D sb sa) (hm2 : 3 * a ≤ m + 2) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (hX : excess (ga sa) a = 0) :
    (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) ≤ 2 * (3 * ((excess (gb sb) b + 2) * (excess (gb sb) b + 2))) := by
  have e := sqd_two h.ga_lt hX hm2
  have f := sqd_le (gb_lt sb) hn
  have y := excess_nonneg (gb sb) b
  have g := Int.mul_le_mul (by omega : excess (gb sb) b + (3 * b - n) ≤ excess (gb sb) b + 2) (by omega : excess (gb sb) b + (3 * b - n) ≤ excess (gb sb) b + 2) (by omega) (by omega)
  exact Int.mul_le_mul e.2 (by omega) f.1 (by omega)
/-- **There are at most `5000 b / a` wrong edges between opposite groups** in a drawing with at most as many crossings as the construction. -/
theorem Close.wide_count (h : Close L a b D sb sa) (hL : 1000000 ≤ L) (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 2) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (ha : 1000 ≤ a) (hab : a ≤ b) (hX : excess (ga sa) a = 0)
    (hc : 4 * (crossings D : Int) ≤ tri a (3 * a - m) * tri b (3 * b - n)) : (a : Int) * MM D sb sa ≤ 5000 * b := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have t := h.total_inv (by omega) hm hn (by omega) (by omega)
  have sq := h.sq_wide hm2 hn hn2 hX
  have dx := dx_le (D := D) (sb := sb) (sa := sa)
  have ay : 2 * ((a : Int) * excess (gb sb) b * (a * excess (gb sb) b)) ≤ 9 * AY b D sb sa := h.large_b (by omega) (by omega)
  have y := excess_nonneg (gb sb) b
  have cM := ct_types (D := D) (sb := sb) (sa := sa)
  have cL := ct_nonneg (OL (gb sb) (ga sa) (off D sb sa))
  have cR := ct_nonneg (OR (gb sb) (ga sa) (off D sb sa))
  -- the values of the edges
  have vL := h.value_L (by omega) hm hn (δ := 1) (by decide) (by omega) hn2 ha (by omega)
  have vR := h.value_R (by omega) hm hn (δ := 1) (by decide) (by omega) hn2 ha (by omega)
  unfold lossFull at vL vR
  rw [hX] at vL vR
  have sum : ∀ (O : Fin n → Fin m → Bool) (V : Fin n → Fin m → Int) (l : Fin n → Int) (l' : Fin m → Int),
      (∀ q p, O q p = true → 3 * (a * l q) + 3 * (b * l' p) - 5 * (a + b * 1) - 20 * (a * excess (gb sb) b + b * 0) ≤ V q p) →
      (su fun q => su fun p => bi (O q p) * (a * l q)) + (su fun q => su fun p => bi (O q p) * (2 * a * l q + 3 * b * l' p)) ≤
        (su fun q => su fun p => bi (O q p) * V q p) + (5 * (a + b) + 20 * (a * excess (gb sb) b)) * ct O := fun O V l l' hV => by
    unfold ct
    rw [← su_smul, ← su_add, ← su_add]
    refine su_le fun q => ?_
    rw [← su_smul, ← su_add, ← su_add]
    refine su_le fun p => ?_
    cases r : O q p
    · simp only [bi_false (p := false) rfl]; omega
    · have := hV q p r
      simp only [bi_true (p := true) rfl, Int.one_mul, Int.mul_one]
      grind
  have sL := sum _ _ _ _ vL
  have sR := sum _ _ _ _ vR
  -- few edges at every vertex
  have wt : ∀ (O : Fin n → Fin m → Bool) (l : Fin n → Int), (su fun q => su fun p => bi (O q p) * (a * (l q + 1))) = (su fun q => su fun p => bi (O q p) * (a * l q)) + a * ct O := fun O l => by
    unfold ct
    rw [← su_smul, ← su_add]
    refine su_congr fun q => ?_
    rw [← su_smul, ← su_add]
    exact su_congr fun p => by grind
  have wL := h.weight_b _ (fun q p r => ol_op q p r) ob
  have wR := h.weight_b _ (fun q p r => or_op q p r) ob.rev
  rw [wt] at wL wR
  -- the number `θ`
  obtain ⟨θ, t1, t2⟩ : ∃ θ : Int, 7 * (b : Int) ≤ a * θ ∧ (a : Int) * θ ≤ 8 * b := by
    refine ⟨7 * (b : Int) / a + 1, ?_, ?_⟩
    · have k1 := Int.mul_ediv_add_emod (7 * (b : Int)) a
      have k2 := Int.emod_lt_of_pos (7 * (b : Int)) (by omega : 0 < (a : Int))
      have k3 : (a : Int) * (7 * (b : Int) / a + 1) = a * (7 * (b : Int) / a) + a := by grind
      omega
    · have k1 := Int.mul_ediv_add_emod (7 * (b : Int)) a
      have k2 := Int.emod_nonneg (7 * (b : Int)) (by omega : (a : Int) ≠ 0)
      have k3 : (a : Int) * (7 * (b : Int) / a + 1) = a * (7 * (b : Int) / a) + a := by grind
      omega
  have nL := near_count ob oa h.ga_lt (OL (gb sb) (ga sa) (off D sb sa)) (fun i => pl i 2) (fun q p r => opp_rev (gb_lt sb q) (ol_iff r)) θ
  have nR := near_count ob.rev oa.rev h.ga_lt (OR (gb sb) (ga sa) (off D sb sa)) (fun i => pl i 2) (fun q p r => opp_rev (gb_lt sb q) (or_iff r)) θ
  have fL := far_weight (Rb := LB D sb) (Ra := LA D sa) (OL (gb sb) (ga sa) (off D sb sa)) (A := a) (B := 3 * b) (by omega) (by omega)
  have fR := far_weight (Rb := fun x y => LB D sb y x) (Ra := fun x y => LA D sa y x) (OR (gb sb) (ga sa) (off D sb sa)) (A := a) (B := 3 * b) (by omega) (by omega)
  have cn : ∀ (Ra : Fin m → Fin m → Bool) (O : Fin n → Fin m → Bool), 0 ≤ ct (nearA Ra O) ∧ ct (nearA Ra O) ≤ ct O := fun Ra O => ⟨ct_nonneg _, su_le fun q => su_le fun p => bi_le fun r => (Bool.and_eq_true_iff.1 r).1⟩
  have cnL := cn (LA D sa) (OL (gb sb) (ga sa) (off D sb sa))
  have cnR := cn (fun x y => LA D sa y x) (OR (gb sb) (ga sa) (off D sb sa))
  have aL := Int.mul_le_mul_of_nonneg_left nL (by omega : 0 ≤ (a : Int))
  have aR := Int.mul_le_mul_of_nonneg_left nR (by omega : 0 ≤ (a : Int))
  refine count_num (Y := excess (gb sb) b) (M1 := ct (nearA (LA D sa) (OL (gb sb) (ga sa) (off D sb sa))) + ct (nearA (fun x y => LA D sa y x) (OR (gb sb) (ga sa) (off D sb sa))))
    (M2 := ct (OL (gb sb) (ga sa) (off D sb sa)) - ct (nearA (LA D sa) (OL (gb sb) (ga sa) (off D sb sa))) + (ct (OR (gb sb) (ga sa) (off D sb sa)) - ct (nearA (fun x y => LA D sa y x) (OR (gb sb) (ga sa) (off D sb sa)))))
    (AY := AY b D sb sa) (θ := θ) (W1 := (su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * (a * lf (LB D sb) q)) + su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * (a * lf (fun x y => LB D sb y x) q))
    (W2 := (su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * (2 * a * lf (LB D sb) q + 3 * b * lf (LA D sa) p)) +
      su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * (2 * a * lf (fun x y => LB D sb y x) q + 3 * b * lf (fun x y => LA D sa y x) p))
    (by omega) (by omega) (by omega : (1000000 : Int) ≤ L) y (by omega) (by omega) (by omega) ?_ ?_ ay sq ?_ t1 t2
  · have e : (5 * ((a : Int) + b) + 20 * (a * excess (gb sb) b)) * MM D sb sa = (5 * (a + b) + 20 * (a * excess (gb sb) b)) * ct (OL (gb sb) (ga sa) (off D sb sa)) + (5 * (a + b) + 20 * (a * excess (gb sb) b)) * ct (OR (gb sb) (ga sa) (off D sb sa)) := by
      rw [← cM, Int.mul_add]
    have sR' : (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * (a * lf (fun x y => LB D sb y x) q)) +
      (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * (2 * a * lf (fun x y => LB D sb y x) q + 3 * b * lf (fun x y => LA D sa y x) p)) ≤ _ := sR
    rw [e]; omega
  · have e : MM D sb sa * MM D sb sa ≤ 2 * (ct (OL (gb sb) (ga sa) (off D sb sa)) * ct (OL (gb sb) (ga sa) (off D sb sa))) + 2 * (ct (OR (gb sb) (ga sa) (off D sb sa)) * ct (OR (gb sb) (ga sa) (off D sb sa))) := by
      rw [← cM]
      have := mul_self_nonneg (ct (OL (gb sb) (ga sa) (off D sb sa)) - ct (OR (gb sb) (ga sa) (off D sb sa))); grind
    have e2 := Int.mul_le_mul_of_nonneg_left e (by omega : 0 ≤ (L : Int))
    have e3 : (a : Int) * MM D sb sa = a * ct (OL (gb sb) (ga sa) (off D sb sa)) + a * ct (OR (gb sb) (ga sa) (off D sb sa)) := by rw [← cM, Int.mul_add]
    rw [Int.mul_add, Int.mul_left_comm (L : Int) 2, Int.mul_left_comm (L : Int) 2] at e2
    omega
  · have fL' : (a : Int) * ((su fun q => su fun p => bi (nearA (LA D sa) (OL (gb sb) (ga sa) (off D sb sa)) q p) * (2 * lf (LB D sb) q + 1)) - ct (nearA (LA D sa) (OL (gb sb) (ga sa) (off D sb sa)))) +
      21 * b * (ct (OL (gb sb) (ga sa) (off D sb sa)) - ct (nearA (LA D sa) (OL (gb sb) (ga sa) (off D sb sa)))) ≤
        su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * (2 * a * lf (LB D sb) q + 3 * b * lf (LA D sa) p) := by
      rw [show (21 : Int) * b = 7 * (3 * b) by omega]; exact fL
    have fR' : (a : Int) * ((su fun q => su fun p => bi (nearA (fun x y => LA D sa y x) (OR (gb sb) (ga sa) (off D sb sa)) q p) * (2 * lf (fun x y => LB D sb y x) q + 1)) - ct (nearA (fun x y => LA D sa y x) (OR (gb sb) (ga sa) (off D sb sa)))) +
      21 * b * (ct (OR (gb sb) (ga sa) (off D sb sa)) - ct (nearA (fun x y => LA D sa y x) (OR (gb sb) (ga sa) (off D sb sa)))) ≤
        su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * (2 * a * lf (fun x y => LB D sb y x) q + 3 * b * lf (fun x y => LA D sa y x) p) := by
      rw [show (21 : Int) * b = 7 * (3 * b) by omega]; exact fR
    generalize (su fun q => su fun p => bi (nearA (LA D sa) (OL (gb sb) (ga sa) (off D sb sa)) q p) * (2 * lf (LB D sb) q + 1)) = x1 at *
    generalize (su fun q => su fun p => bi (nearA (fun x y => LA D sa y x) (OR (gb sb) (ga sa) (off D sb sa)) q p) * (2 * lf (fun x y => LB D sb y x) q + 1)) = x2 at *
    generalize ct (nearA (LA D sa) (OL (gb sb) (ga sa) (off D sb sa))) = y1 at *
    generalize ct (nearA (fun x y => LA D sa y x) (OR (gb sb) (ga sa) (off D sb sa))) = y2 at *
    refine Int.le_trans ?_ (Int.add_le_add fL' fR')
    have : (a : Int) * (2 * θ * (y1 + y2) - 78 * (θ * θ) - (y1 + y2)) = a * (2 * θ * y1) + a * (2 * θ * y2) - a * y1 - a * y2 - 78 * (a * (θ * θ)) := by grind
    have : (a : Int) * (x1 + 39 * (θ * θ)) = a * x1 + 39 * (a * (θ * θ)) := by grind
    have : (a : Int) * (x2 + 39 * (θ * θ)) = a * x2 + 39 * (a * (θ * θ)) := by grind
    have : (a : Int) * (x1 - y1) = a * x1 - a * y1 := Int.mul_sub _ _ _
    have : (a : Int) * (x2 - y2) = a * x2 - a * y2 := Int.mul_sub _ _ _
    have := Int.mul_add (21 * (b : Int)) (ct (OL (gb sb) (ga sa) (off D sb sa)) - y1) (ct (OR (gb sb) (ga sa) (off D sb sa)) - y2)
    omega
end
end BookCrossing.Stable
