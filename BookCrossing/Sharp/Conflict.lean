import BookCrossing.Sharp.Coarse2
/-!
# Conflicts between two neighbouring groups

If many vertices of a group have a wrong edge to the group on their right side, and many vertices of that group have a wrong edge back, then there are many additional crossings.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem su_exists {n : Nat} {p : Fin n → Bool} (h : 1 ≤ su fun i => bi (p i)) : ∃ i, p i = true := by
  by_cases g : ∃ i, p i = true
  · exact g
  · exfalso
    have : (su fun i => bi (p i)) = 0 := su_zero fun i => bi_false (by
      cases e : p i
      · rfl
      · exact absurd ⟨i, e⟩ g)
    omega

theorem small_int1000 {L y X : Int} (hL : 1000 ≤ L) (h0 : 0 ≤ X) (h : L * X ≤ y) : 1000 * X ≤ y :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_right hL h0) h

section
variable {n m : Nat} (J : Fin n → Nat) (I : Fin m → Nat) (Rb : Fin n → Fin n → Bool) (Ra : Fin m → Fin m → Bool) (f : Fin n → Fin m → Nat)
/-- The outer edge `v t` between the groups `j` and `i` has another page than the edges `v s` and `w t`. -/
def SK (j i : Nat) (v w : Fin n) (s t : Fin m) : Bool := (Nat.beq (J v) j && Nat.beq (I s) i) && ((Rb v w && Ra s t) && slk (f v t) (f v s) (f w t))
/-- numbers of wrong edges to the group `i` or `j` -/
def wr (i : Nat) (v : Fin n) : Int := su fun t => bi (Nat.beq (I t) i && !Nat.beq (f v t) 0)
def wc (j : Nat) (t : Fin m) : Int := su fun v => bi (Nat.beq (J v) j && !Nat.beq (f v t) 0)
variable {J I Rb Ra f}
theorem SK_true {j i : Nat} {v w : Fin n} {s t : Fin m} (h1 : J v = j) (h2 : I s = i) (h3 : Rb v w = true) (h4 : Ra s t = true) (h5 : f v t ≠ f v s) (h6 : f v t ≠ f w t) : SK J I Rb Ra f j i v w s t = true := by
  unfold SK slk; rw [beq_iff.2 h1, beq_iff.2 h2, h3, h4, beq_ne h5, beq_ne h6]; rfl

/-- one wrong edge in the middle of the two groups -/
theorem conflict_one (hb : Ord J Rb) (ha : Ord I Ra) {j i : Nat} {a b L : Int} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hL : 1000 ≤ L) {v : Fin n} {c : Fin m} (hv : J v = j) (hc : I c = i) (hf : f v c ≠ 0)
    (gv : b ≤ 8 * rg Rb v) (gc : a ≤ 8 * lf Ra c) (row : L * wr I f i v ≤ a) (col : L * wc J f j c ≤ b) :
    a * b ≤ 1000 * Q4 fun v w s t => bi (SK J I Rb Ra f j i v w s t) := by
  have r1 : 1000 * wr I f i v ≤ a := small_int1000 hL (su_nonneg fun _ => bi_nonneg _) row
  have r2 : 1000 * wc J f j c ≤ b := small_int1000 hL (su_nonneg fun _ => bi_nonneg _) col
  have k1 : rg Rb v - wc J f j c ≤ su fun w => bi (Rb v w && !Nat.beq (f v c) (f w c)) := by
    unfold rg wc
    rw [← su_sub]
    refine su_le fun w => ?_
    cases e : Rb v w
    · have := bi_nonneg (Nat.beq (J w) j && !Nat.beq (f w c) 0)
      rw [Bool.false_and, bi_false (p := false) rfl]; omega
    · rw [Bool.true_and, bi_true (p := true) rfl]
      by_cases g : f v c = f w c
      · rw [← g, beq_ne hf, beq_iff.2 ((hb.grp v w e).symm.trans hv), Nat.beq_refl]; decide
      · rw [beq_ne g]
        have := bi_nonneg (Nat.beq (J w) j && !Nat.beq (f w c) 0)
        rw [Bool.not_false, bi_true (p := true) rfl]; omega
  have k2 : lf Ra c - wr I f i v ≤ su fun s => bi (Ra s c && !Nat.beq (f v c) (f v s)) := by
    unfold lf wr
    rw [← su_sub]
    refine su_le fun s => ?_
    cases e : Ra s c
    · have := bi_nonneg (Nat.beq (I s) i && !Nat.beq (f v s) 0)
      rw [Bool.false_and, bi_false (p := false) rfl]; omega
    · rw [Bool.true_and, bi_true (p := true) rfl]
      by_cases g : f v c = f v s
      · rw [← g, beq_ne hf, beq_iff.2 ((ha.grp s c e).trans hc), Nat.beq_refl]; decide
      · rw [beq_ne g]
        have := bi_nonneg (Nat.beq (I s) i && !Nat.beq (f v s) 0)
        rw [Bool.not_false, bi_true (p := true) rfl]; omega
  have k3 : (su fun w => bi (Rb v w && !Nat.beq (f v c) (f w c))) * (su fun s => bi (Ra s c && !Nat.beq (f v c) (f v s))) ≤ Q4 fun v w s t => bi (SK J I Rb Ra f j i v w s t) := by
    rw [← su_mul]
    refine Int.le_trans (su_le fun w => su_le fun s => ?_) (su_ge (F := fun v => su fun w => su fun s => su fun t => bi (SK J I Rb Ra f j i v w s t)) (fun v => su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _) v)
    refine Int.le_trans ?_ (su_ge (F := fun t => bi (SK J I Rb Ra f j i v w s t)) (fun _ => bi_nonneg _) c)
    rw [← bi_and]
    refine bi_le fun r => ?_
    simp only [Bool.and_eq_true] at r
    obtain ⟨⟨e1, e2⟩, e3, e4⟩ := r
    exact SK_true hv ((ha.grp s c e3).trans hc) e1 e3 (not_beq_iff.1 e4) (not_beq_iff.1 e2)
  generalize (su fun w => bi (Rb v w && !Nat.beq (f v c) (f w c))) = X at k1 k3
  generalize (su fun s => bi (Ra s c && !Nat.beq (f v c) (f v s))) = Y at k2 k3
  have k4 := Int.mul_le_mul (by omega : 100 * a ≤ 1000 * Y) (by omega : 100 * b ≤ 1000 * X) (by omega) (by omega)
  have k5 := Int.mul_nonneg ha0 hb0
  grind

/-- **The conflict**: many vertices of the left group with a wrong edge to the right group, and many vertices of the right group with a wrong edge to the left group. -/
theorem conflict (hb : Ord J Rb) (ha : Ord I Ra) {j i : Nat} {a b L : Int} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hL : 1000 ≤ L)
    (row : ∀ v, J v = j → b ≤ 8 * rg Rb v → L * wr I f i v ≤ a) (col : ∀ t, I t = i → a ≤ 8 * lf Ra t → L * wc J f j t ≤ b)
    (V : Fin n → Bool) (T : Fin m → Bool) (hV : ∀ v, V v = true → J v = j ∧ b ≤ 8 * rg Rb v ∧ 1 ≤ wr I f i v) (hT : ∀ t, T t = true → I t = i ∧ a ≤ 8 * lf Ra t ∧ 1 ≤ wc J f j t) :
    a * b ≤ 1000 * (Q4 fun v w s t => bi (SK J I Rb Ra f j i v w s t)) ∨
      (su fun v => bi (V v)) * (1000 * (su fun t => bi (T t)) - a) ≤ 1000 * Q4 fun v w s t => bi (SK J I Rb Ra f j i v w s t) := by
  by_cases H : ∃ v c, J v = j ∧ I c = i ∧ f v c ≠ 0 ∧ b ≤ 8 * rg Rb v ∧ a ≤ 8 * lf Ra c
  · obtain ⟨v, c, h1, h2, h3, h4, h5⟩ := H
    exact Or.inl (conflict_one hb ha ha0 hb0 hL h1 h2 h3 h4 h5 (row v h1 h4) (col c h2 h5))
  · right
    show _ ≤ 1000 * su fun v => su fun w => su fun s => su fun t => bi (SK J I Rb Ra f j i v w s t)
    rw [← su_smul' (1000 * (su fun t => bi (T t)) - a) fun v => bi (V v), ← su_smul 1000 fun v => su fun w => su fun s => su fun t => bi (SK J I Rb Ra f j i v w s t)]
    refine su_le fun v => ?_
    cases e : V v
    · rw [bi_false (p := false) rfl, Int.zero_mul]
      have : 0 ≤ su fun w => su fun s => su fun t => bi (SK J I Rb Ra f j i v w s t) := su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
      omega
    · rw [bi_true (p := true) rfl, Int.one_mul]
      obtain ⟨v1, v2, v3⟩ := hV v e
      obtain ⟨c, hc⟩ := su_exists v3
      have hc := Bool.and_eq_true_iff.1 hc
      have c1 := beq_iff.1 hc.1
      have c2 := not_beq_iff.1 hc.2
      have r1 : 1000 * wr I f i v ≤ a := small_int1000 hL (su_nonneg fun _ => bi_nonneg _) (row v v1 v2)
      have k1 : (su fun t => bi (T t)) - wr I f i v ≤ su fun t => bi (T t && Nat.beq (f v t) 0) := by
        unfold wr
        rw [← su_sub]
        refine su_le fun t => ?_
        cases g : T t
        · have := bi_nonneg (Nat.beq (I t) i && !Nat.beq (f v t) 0)
          rw [Bool.false_and, bi_false (p := false) rfl]; omega
        · rw [beq_iff.2 (hT t g).1, Bool.true_and, Bool.true_and]
          cases Nat.beq (f v t) 0 <;> decide
      have k2 : (su fun t => bi (T t && Nat.beq (f v t) 0)) ≤ su fun w => su fun s => su fun t => bi (SK J I Rb Ra f j i v w s t) := by
        have cm : (su fun w => su fun s => su fun t => bi (SK J I Rb Ra f j i v w s t)) = su fun t => su fun w => su fun s => bi (SK J I Rb Ra f j i v w s t) := by
          rw [su_comm fun t w => su fun s => bi (SK J I Rb Ra f j i v w s t)]
          exact su_congr fun w => su_comm _
        rw [cm]
        refine su_le fun t => ?_
        cases g : (T t && Nat.beq (f v t) 0)
        · exact su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
        · have g := Bool.and_eq_true_iff.1 g
          obtain ⟨t1, t2, t3⟩ := hT t g.1
          obtain ⟨r, hr⟩ := su_exists t3
          have hr := Bool.and_eq_true_iff.1 hr
          have r1 := beq_iff.1 hr.1
          have r2 := not_beq_iff.1 hr.2
          have f0 := beq_iff.1 g.2
          refine Int.le_trans ?_ (su_ge2 (F := fun w s => bi (SK J I Rb Ra f j i v w s t)) (fun _ _ => bi_nonneg _) r c)
          have q1 : ¬a ≤ 8 * lf Ra c := fun z => H ⟨v, _, v1, c1, c2, v2, z⟩
          have q2 : ¬b ≤ 8 * rg Rb r := fun z => H ⟨r, t, r1, t1, r2, z, t2⟩
          have o1 : Rb v r = true := by
            rcases hb.tot v r (v1.trans r1.symm) with z | z | z
            · subst z; exact absurd v2 q2
            · exact z
            · exfalso
              have : rg Rb v ≤ rg Rb r := su_le fun w => bi_le fun y => hb.tra _ _ _ z y
              omega
          have o2 : Ra c t = true := by
            rcases ha.tot _ t (c1.trans t1.symm) with z | z | z
            · subst z; exact absurd t2 q1
            · exact z
            · exfalso
              have : lf Ra t ≤ lf Ra c := su_le fun w => bi_le fun y => ha.tra _ _ _ y z
              omega
          rw [bi_true (SK_true v1 c1 o1 o2 (by rw [f0]; exact fun z => c2 z.symm) (by rw [f0]; exact fun z => r2 z.symm))]
          decide
      omega
end
end BookCrossing.Stable
