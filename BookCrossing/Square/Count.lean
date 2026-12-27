import BookCrossing.Square.Near
import BookCrossing.Square.Part
/-!
# How many vertices of `A_{c+2}` are late, and how many are not
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

/-- `10 ^ 24` -/
local notation "𝓔" => (1000000000000000000000000 : Int)

section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int} {p s : Fin m}
theorem SP_nonneg : 0 ≤ SP D sb sa a b c := by
  have n0 := SXB_nonneg (D := D) (sb := sb) (sa := sa) a (pl c 2)
  have n2 := SXA_nonneg (D := D) (sb := sb) (sa := sa) b c
  have n3 := SXA_nonneg (D := D) (sb := sb) (sa := sa) b (pl c 1)
  have n4 := SXA_nonneg (D := D) (sb := sb) (sa := sa) b (pl c 2)
  have y1 := SQR_nonneg (D := D) (sb := sb) (sa := sa) c
  have y2 := SQR_nonneg (D := D) (sb := sb) (sa := sa) (pl c 1)
  have y3 := SQR_nonneg (D := D) (sb := sb) (sa := sa) (pl c 2)
  have y4 := SQL_nonneg (D := D) (sb := sb) (sa := sa) c
  have y5 := SQL_nonneg (D := D) (sb := sb) (sa := sa) (pl c 1)
  have y6 := SQL_nonneg (D := D) (sb := sb) (sa := sa) (pl c 2)
  unfold SP; omega
theorem SP_sql : 4 * SQL D sb sa (pl c 2) ≤ SP D sb sa a b c := by
  have n0 := SXB_nonneg (D := D) (sb := sb) (sa := sa) a (pl c 2)
  have n2 := SXA_nonneg (D := D) (sb := sb) (sa := sa) b c
  have n3 := SXA_nonneg (D := D) (sb := sb) (sa := sa) b (pl c 1)
  have n4 := SXA_nonneg (D := D) (sb := sb) (sa := sa) b (pl c 2)
  have y1 := SQR_nonneg (D := D) (sb := sb) (sa := sa) c
  have y2 := SQR_nonneg (D := D) (sb := sb) (sa := sa) (pl c 1)
  have y3 := SQR_nonneg (D := D) (sb := sb) (sa := sa) (pl c 2)
  have y4 := SQL_nonneg (D := D) (sb := sb) (sa := sa) c
  have y5 := SQL_nonneg (D := D) (sb := sb) (sa := sa) (pl c 1)
  unfold SP; omega
/-- the last `a / q` vertices of `A_{c+2}` -/
def NE (D : BookDrawing m n 3) (sa : Fin m → Nat) (a c : Nat) (q : Int) : Int := su fun s => bi (Nat.beq (ga sa s) (pl c 2) && decide (q * rg (LA D sa) s < (a : Int)))
theorem Cor.near_le (h : Cor R L a b D sb sa c μ τ β p s) {q : Int} (hq : 8 ≤ q) : 0 ≤ NE D sa a c q ∧ q * NE D sa a c q ≤ 2 * a + q ∧ 4 * NE D sa a c q ≤ a + 4 := by
  have oa := ord_a (D := D) h.near.ra
  have n0 : 0 ≤ NE D sa a c q := su_nonneg fun _ => bi_nonneg _
  have k : q * NE D sa a c q ≤ 2 * a + q := oa.rev.few _ (pl c 2) (fun v r => beq_iff.1 (Bool.and_eq_true_iff.1 r).1) (by omega) (by omega) fun v r => by
    have r := of_decide_eq_true (Bool.and_eq_true_iff.1 r).2
    show q * (2 * rg (LA D sa) v + 1) ≤ _
    rw [Int.mul_add, Int.mul_left_comm]; omega
  refine ⟨n0, k, ?_⟩
  rcases (by omega : NE D sa a c q = 0 ∨ 1 ≤ NE D sa a c q) with e | e
  · omega
  · have := Int.mul_le_mul_of_nonneg_right hq (by omega : 0 ≤ NE D sa a c q - 1)
    rw [Int.mul_sub, Int.mul_sub] at this; omega
/-- only few vertices have a wrong edge to `B_c` -/
theorem Cor.tq_small (h : Cor R L a b D sb sa c μ τ β p s) {q : Int} (hq : 8 ≤ q) (hL : 2 * q ≤ L) (hS : 5 * (q * SP D sb sa a b c) < a * b) : 5 * (q * TQ D sb sa a c q) ≤ a := by
  have z := h.drw.reg.sizes
  have k := Int.le_trans (h.clean_q hq hL hS) (SP_sql (D := D) (sb := sb) (sa := sa) (a := a) (b := b) (c := c))
  refine Int.le_of_mul_le_mul_left (a := (b : Int)) ?_ (by omega)
  have p1 := Int.mul_le_mul_of_nonneg_left k (by omega : 0 ≤ q)
  have e : (b : Int) * (5 * (q * TQ D sb sa a c q)) = 5 * (q * (b * TQ D sb sa a c q)) := by grind
  rw [e, Int.mul_comm (b : Int) a]
  omega
/-- the vertices of `A_{c+2}` before `t` -/
theorem Cor.before (h : Cor R L a b D sb sa c μ τ β p s) {t : Fin m} (it : ga sa t = pl c 2) (q : Int) : lf (LA D sa) t ≤ cb D sb sa t + TQ D sb sa a c q + NE D sa a c q := by
  have oa := ord_a (D := D) h.near.ra
  unfold lf cb TQ NE
  rw [← su_add, ← su_add]
  refine su_le fun s => ?_
  cases r : LA D sa s t
  · have k1 := bi_nonneg (Nat.beq (ga sa s) (pl c 2) && (!cln D sb sa s && !decide (q * rg (LA D sa) s < (a : Int))))
    have k2 := bi_nonneg (Nat.beq (ga sa s) (pl c 2) && decide (q * rg (LA D sa) s < (a : Int)))
    rw [Bool.false_and, bi_false (p := false) rfl]; omega
  · rw [beq_iff.2 ((oa.grp s t r).trans it)]
    cases cln D sb sa s <;> cases decide (q * rg (LA D sa) s < (a : Int)) <;> decide
/-- the vertices with a wrong edge to `B_c` for which only few vertices are before them are not near the end -/
theorem Cor.uc_far (h : Cor R L a b D sb sa c μ τ β p s) {q k : Int} (hq : 100 ≤ q) (hL : 2 * q ≤ L) (hS : 5 * (q * SP D sb sa a b c) < a * b) (hk : 0 ≤ k) (kb : 100 * (k * k) ≤ 67 * b) {t : Fin m} (r1 : ga sa t = pl c 2) (r3 : 2 * cb D sb sa t ≤ k) :
    (a : Int) ≤ q * rg (LA D sa) t := by
  have oa := ord_a (D := D) h.near.ra
  have z := h.drw.reg.sizes
  have r5 := h.drw.reg.r5
  have k2 : 10 * k ≤ 15 * a := by
    refine Int.not_lt.1 fun g => ?_
    have := Int.mul_le_mul (Int.le_of_lt g) (Int.le_of_lt g) (by omega) (by omega)
    have e : 10 * k * (10 * k) = 100 * (k * k) := by grind
    have e2 : 15 * (a : Int) * (15 * a) = 225 * (a * a) := by grind
    have := Int.mul_pos (by omega : 0 < (a : Int)) (by omega : 0 < (a : Int))
    omega
  have t1 := h.tq_small (by omega) hL hS
  have t0 := TQ_nonneg (D := D) (sb := sb) (sa := sa) (a := a) (c := c) q
  have t2 := Int.mul_le_mul_of_nonneg_right hq t0
  have nr := h.near_le (by omega : 8 ≤ q)
  have n1 : 100 * (NE D sa a c q - 1) ≤ 2 * a := by
    rcases (by omega : NE D sa a c q = 0 ∨ 1 ≤ NE D sa a c q) with e | e
    · omega
    · have := Int.mul_le_mul_of_nonneg_right hq (by omega : 0 ≤ NE D sa a c q - 1)
      rw [Int.mul_sub q] at this; omega
  refine Int.not_lt.1 fun g => ?_
  have m1 := Int.mul_le_mul_of_nonneg_right hq (rg_nonneg (R := LA D sa) t)
  have sz := oa.size t
  rw [r1, h.sizes.2.2.1] at sz
  have b1 := h.before r1 q
  omega
/-- **All pairs of vertices** of `A_{c+2}` whose first vertex has no wrong edge to `B_c` -/
theorem Cor.pc_all (h : Cor R L a b D sb sa c μ τ β p s) {k : Int} (far : ∀ t, ga sa t = pl c 2 → 2 * cb D sb sa t ≤ k → 1 ≤ rg (LA D sa) t) :
    a * (a - 1) ≤ 2 * PC D sb sa p k + 4 * ((a - 1) * DN D sb sa c) := by
  have oa := ord_a (D := D) h.near.ra
  have z := h.drw.reg.sizes
  -- all pairs
  have pr := pairs_in oa (fun t => Nat.beq (ga sa t) (pl c 2)) (pl c 2) fun t r => beq_iff.1 r
  have e : (su fun s => bi (Nat.beq (ga sa s) (pl c 2))) = a := h.sizes.2.2.1
  rw [e] at pr
  -- each vertex has at most `a - 1` vertices before and after it
  have rk : ∀ t, ga sa t = pl c 2 → lf (LA D sa) t ≤ a - 1 ∧ rg (LA D sa) t ≤ a - 1 := fun t it => by
    have sz := oa.size t
    rw [it, h.sizes.2.2.1] at sz
    have := lf_nonneg (R := LA D sa) t
    have := rg_nonneg (R := LA D sa) t
    omega
  have cbl : ∀ t, cb D sb sa t ≤ lf (LA D sa) t := fun t => su_le fun s => bi_le fun r => (Bool.and_eq_true_iff.1 r).1
  have k1 : (su fun v => su fun w => bi (LA D sa v w) * bi (Nat.beq (ga sa v) (pl c 2) && Nat.beq (ga sa w) (pl c 2))) ≤ (su fun t => bi (Nat.beq (ga sa t) (pl c 2)) * cb D sb sa t) + (a - 1) * DN D sb sa c := by
    have e1 : (su fun t => bi (Nat.beq (ga sa t) (pl c 2)) * cb D sb sa t) = su fun s => su fun t => bi (Nat.beq (ga sa t) (pl c 2)) * bi (LA D sa s t && cln D sb sa s) := by
      rw [su_comm fun s t => bi (Nat.beq (ga sa t) (pl c 2)) * bi (LA D sa s t && cln D sb sa s)]
      exact su_congr fun t => (su_smul _ _).symm
    unfold DN
    rw [e1, ← su_smul, ← su_add]
    refine su_le fun v => ?_
    by_cases iv : ga sa v = pl c 2
    · cases q : cln D sb sa v
      · have rl := (rk v iv).2
        have r0 := rg_nonneg (R := LA D sa) v
        have n1 : 0 ≤ su fun t => bi (Nat.beq (ga sa t) (pl c 2)) * bi (LA D sa v t && false) := su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (bi_nonneg _)
        have k2 : (su fun w => bi (LA D sa v w) * bi (Nat.beq (ga sa v) (pl c 2) && Nat.beq (ga sa w) (pl c 2))) ≤ rg (LA D sa) v := su_le fun w => by
          have := Int.mul_le_mul_of_nonneg_left (bi_01 (Nat.beq (ga sa v) (pl c 2) && Nat.beq (ga sa w) (pl c 2))).2 (bi_nonneg (LA D sa v w)); omega
        rw [iv, Nat.beq_refl] at k2 ⊢
        by_cases g : 1 ≤ rg (LA D sa) v
        · rw [decide_eq_true g, show bi (true && (!false && true)) = 1 from rfl]; omega
        · rw [decide_eq_false g, show bi (true && (!false && false)) = 0 from rfl]; omega
      · have n1 : (0 : Int) ≤ (a - 1) * bi (Nat.beq (ga sa v) (pl c 2) && (!true && decide (1 ≤ rg (LA D sa) v))) := Int.mul_nonneg (by omega) (bi_nonneg _)
        refine Int.le_trans (su_le fun w => ?_) (Int.le_add_of_nonneg_right n1)
        rw [iv, Nat.beq_refl, Bool.true_and, Bool.and_true, Int.mul_comm]; exact Int.le_refl _
    · have n1 : (0 : Int) ≤ (a - 1) * bi (Nat.beq (ga sa v) (pl c 2) && (!cln D sb sa v && decide (1 ≤ rg (LA D sa) v))) := Int.mul_nonneg (by omega) (bi_nonneg _)
      have n2 : 0 ≤ su fun t => bi (Nat.beq (ga sa t) (pl c 2)) * bi (LA D sa v t && cln D sb sa v) := su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (bi_nonneg _)
      rw [su_zero fun w => by rw [beq_ne iv, Bool.false_and]; exact Int.mul_zero _]
      omega
  have k2 : (su fun t => bi (Nat.beq (ga sa t) (pl c 2)) * cb D sb sa t) ≤ PC D sb sa p k + (a - 1) * DN D sb sa c := by
    unfold PC DN
    rw [← su_smul, ← su_add]
    refine su_le fun t => ?_
    have c0 := cb_nonneg (D := D) (sb := sb) (sa := sa) t
    have n1 : (0 : Int) ≤ (a - 1) * bi (Nat.beq (ga sa t) (pl c 2) && (!cln D sb sa t && decide (1 ≤ rg (LA D sa) t))) := Int.mul_nonneg (by omega) (bi_nonneg _)
    have n2 := Int.mul_nonneg (bi_nonneg (LA D sa p t && (cln D sb sa t || decide (k < 2 * cb D sb sa t)))) c0
    by_cases it : ga sa t = pl c 2
    · have cl := cbl t
      have rl := (rk t it).1
      have it := beq_iff.2 it
      by_cases g : p = t
      · subst g
        have lp := h.lp
        have cp : cb D sb sa p = 0 := by omega
        rw [cp, Int.mul_zero, Int.mul_zero]; omega
      · have ht : LA D sa p t = true := by rw [h.after t, decide_eq_false g, it]; rfl
        rw [it] at n1
        rw [ht] at n2
        rw [ht, it, bi_true (p := true) rfl, Int.one_mul]
        cases q : cln D sb sa t
        · rw [q] at n1 n2
          by_cases f : k < 2 * cb D sb sa t
          · rw [decide_eq_true f, show bi (true && (false || true)) = 1 from rfl, Int.one_mul]; omega
          · have f' := far t (beq_iff.1 it) (by omega)
            rw [decide_eq_true f', show bi (true && (!false && true)) = 1 from rfl]; omega
        · rw [q] at n1
          rw [Bool.true_or, show bi (true && true) = 1 from rfl, Int.one_mul]; omega
    · rw [beq_ne it, bi_false (p := false) rfl, Int.zero_mul]
      rw [beq_ne it] at n1; omega
  have e2 : (a : Int) * (a - 1) = a * a - a := by grind
  rw [e2]
  omega
/-- the other vertices with a wrong edge to `B_c` -/
theorem Cor.le_dn (h : Cor R L a b D sb sa c μ τ β p s) {k : Int} (hk : 0 ≤ k) : ∃ y : Int, 0 ≤ y ∧ y ≤ k ∧ (k + DN D sb sa c ≤ a - 1 → y = 0) ∧ LE D sb sa p k ≤ k * DN D sb sa c + y := by
  have oa := ord_a (D := D) h.near.ra
  have z := h.drw.reg.sizes
  -- the last vertex
  obtain ⟨z, z1, z2⟩ := oa.rev.exists_first p
  have z1 : ga sa z = pl c 2 := z1.trans h.hp
  have z2 : rg (LA D sa) z = 0 := z2
  have sz := oa.size z
  rw [z1, h.sizes.2.2.1, z2] at sz
  have c1 : lf (LA D sa) z ≤ cb D sb sa z + DN D sb sa c := by
    unfold lf cb DN
    rw [← su_add]
    refine su_le fun t => ?_
    have n1 := bi_nonneg (Nat.beq (ga sa t) (pl c 2) && (!cln D sb sa t && decide (1 ≤ rg (LA D sa) t)))
    cases r : LA D sa t z
    · rw [Bool.false_and, bi_false (p := false) rfl]; omega
    · cases q : cln D sb sa t
      · have r5 : 1 ≤ rg (LA D sa) t := ex_su (P := fun u => LA D sa t u) r
        rw [(oa.grp t z r).trans z1, Nat.beq_refl, decide_eq_true r5]; decide
      · rw [q] at n1; rw [show bi (true && true) = 1 from rfl, bi_true (p := true) rfl]; omega
  have key : LE D sb sa p k ≤ k * DN D sb sa c + bi (decide (cb D sb sa z < k)) * k := by
    unfold LE DN
    have e : bi (decide (cb D sb sa z < k)) * k = su fun t => bi (decide (z = t)) * (bi (decide (cb D sb sa t < k)) * k) := (su_eq z fun t => bi (decide (cb D sb sa t < k)) * k).symm
    rw [e, ← su_smul, ← su_add]
    refine su_le fun t => ?_
    have n1 := Int.mul_nonneg hk (bi_nonneg (Nat.beq (ga sa t) (pl c 2) && (!cln D sb sa t && decide (1 ≤ rg (LA D sa) t))))
    have n2 := Int.mul_nonneg (bi_nonneg (decide (z = t))) (Int.mul_nonneg (bi_nonneg (decide (cb D sb sa t < k))) hk)
    cases r : (LA D sa p t && (!cln D sb sa t && (decide (cb D sb sa t < k) && decide (k < 2 * cb D sb sa t))))
    · rw [bi_false (p := false) rfl, Int.zero_mul]; omega
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at r
      obtain ⟨r1, r2, r3, r4⟩ := r
      have it := h.grp_after r1
      rw [bi_true (p := true) rfl, Int.one_mul]
      by_cases g : z = t
      · subst g
        rw [decide_eq_true rfl, decide_eq_true r3, bi_true (p := true) rfl]; omega
      · have r5 : 1 ≤ rg (LA D sa) t := by
          rcases oa.tot t z (it.trans z1.symm) with e | e | e
          · exact absurd e.symm g
          · exact ex_su (P := fun u => LA D sa t u) e
          · have := ex_su (P := fun u => LA D sa z u) e
            unfold rg at z2; omega
        rw [r2, it, Nat.beq_refl, decide_eq_true r5, show bi (true && (!false && true)) = 1 from rfl]; omega
  refine ⟨bi (decide (cb D sb sa z < k)) * k, Int.mul_nonneg (bi_nonneg _) hk, ?_, fun g => ?_, key⟩
  · have := Int.mul_le_mul_of_nonneg_right (bi_01 (decide (cb D sb sa z < k))).2 hk; omega
  · rw [decide_eq_false (by omega), bi_false (p := false) rfl, Int.zero_mul]
/-- **Many pairs of vertices** of `A_{c+2}` without a wrong edge to `B_c` -/
theorem Cor.pc_ge (h : Cor R L a b D sb sa c μ τ β p s) (q k : Int) : ∃ x : Int, 0 ≤ x ∧ x * x - x ≤ 2 * PC D sb sa p k ∧ (a : Int) - 1 ≤ x + TQ D sb sa a c q + NE D sa a c q := by
  have oa := ord_a (D := D) h.near.ra
  refine ⟨su fun t => bi (LA D sa p t && cln D sb sa t), su_nonneg fun _ => bi_nonneg _, ?_, ?_⟩
  · have k0 := pairs_in oa (fun t => LA D sa p t && cln D sb sa t) (pl c 2) fun t r => h.grp_after (Bool.and_eq_true_iff.1 r).1
    have k1 : (su fun v => su fun w => bi (LA D sa v w) * bi ((LA D sa p v && cln D sb sa v) && (LA D sa p w && cln D sb sa w))) ≤ PC D sb sa p k := by
      unfold PC
      rw [su_comm fun v w => bi (LA D sa v w) * bi ((LA D sa p v && cln D sb sa v) && (LA D sa p w && cln D sb sa w))]
      refine su_le fun w => ?_
      unfold cb
      rw [← su_smul]
      refine su_le fun v => ?_
      rw [← bi_and, ← bi_and]
      refine bi_le fun r => ?_
      simp only [Bool.and_eq_true, Bool.or_eq_true] at r ⊢
      exact ⟨⟨r.2.2.1, Or.inl r.2.2.2⟩, r.1, r.2.1.2⟩
    omega
  · have e : (su fun t => bi (LA D sa p t)) = a - 1 := h.rest
    rw [← e]
    unfold TQ NE
    rw [← su_add, ← su_add]
    refine su_le fun s => ?_
    cases r : LA D sa p s
    · have k1 := bi_nonneg (Nat.beq (ga sa s) (pl c 2) && (!cln D sb sa s && !decide (q * rg (LA D sa) s < (a : Int))))
      have k2 := bi_nonneg (Nat.beq (ga sa s) (pl c 2) && decide (q * rg (LA D sa) s < (a : Int)))
      rw [Bool.false_and, bi_false (p := false) rfl]; omega
    · rw [beq_iff.2 (h.grp_after r)]
      cases cln D sb sa s <;> cases decide (q * rg (LA D sa) s < (a : Int)) <;> decide
/-- at most `k` vertices are kept -/
theorem Cor.kept_few (h : Cor R L a b D sb sa c μ τ β p s) {k : Int} (hk : 0 ≤ k) : (su fun t => bi (kept D sb sa p k t)) ≤ k := by
  have oa := ord_a (D := D) h.near.ra
  by_cases H : ∃ t, kept D sb sa p k t = true
  · -- the last one
    obtain ⟨t, ht⟩ := H
    have o := oa.only (z := kept D sb sa p k) (j := pl c 2) fun t r => h.grp_after (kept_iff.1 r).1
    obtain ⟨u, u1, u2⟩ := o.rev.exists_first t
    have z0 : onlyz (kept D sb sa p k) t = 0 := by unfold onlyz; rw [ht]; rfl
    have hu : kept D sb sa p k u = true := by rw [← onlyz_beq (kept D sb sa p k) u, u1, z0]; rfl
    have sz := o.size u
    rw [u1, z0] at sz
    have e : gs (onlyz (kept D sb sa p k)) 0 = su fun t => bi (kept D sb sa p k t) := su_congr fun v => by rw [onlyz_beq]
    have u2 : rg (fun v w => LA D sa v w && (kept D sb sa p k v && kept D sb sa p k w)) u = 0 := u2
    have k1 : lf (fun v w => LA D sa v w && (kept D sb sa p k v && kept D sb sa p k w)) u ≤ cb D sb sa u := su_le fun v => bi_le fun q => by
      simp only [Bool.and_eq_true] at q ⊢
      exact ⟨q.1, decide_eq_true (kept_iff.1 q.2.1).2.2⟩
    have := (kept_iff.1 hu).2.1
    rw [e] at sz
    omega
  · rw [su_zero fun t => bi_false (Bool.eq_false_iff.2 fun e => H ⟨t, e⟩)]; exact hk
/-- what the cells of a vertex save in the first rows -/
theorem Cor.kw_le (h : Cor R L a b D sb sa c μ τ β p s) {k : Int} (v : Fin n) : 2 * kw D sb sa p k v ≤ k * k + k := by
  have oa := ord_a (D := D) h.near.ra
  have pr := pairs_in oa (kept D sb sa p k) (pl c 2) fun t r => h.grp_after (kept_iff.1 r).1
  have k1 : (su fun s => su fun t => bi (LA D sa s t) * bi (kept D sb sa p k s && kept D sb sa p k t)) ≤ su fun t => bi (kept D sb sa p k t) * cb D sb sa t := by
    rw [su_comm fun s t => bi (LA D sa s t) * bi (kept D sb sa p k s && kept D sb sa p k t)]
    refine su_le fun t => ?_
    unfold cb
    rw [← su_smul]
    refine su_le fun s => ?_
    rw [← bi_and, ← bi_and]
    refine bi_le fun r => ?_
    simp only [Bool.and_eq_true] at r ⊢
    exact ⟨r.2.2, r.1, decide_eq_true (kept_iff.1 r.2.1).2.2⟩
  have k2 : kw D sb sa p k v ≤ k * (su fun t => bi (kept D sb sa p k t)) - su fun t => bi (kept D sb sa p k t) * cb D sb sa t := by
    unfold kw
    rw [← su_smul, ← su_sub]
    refine su_le fun t => ?_
    cases q : kept D sb sa p k t
    · rw [Bool.false_and, bi_false (p := false) rfl, Int.zero_mul, Int.zero_mul]; omega
    · have := (kept_iff.1 q).2.1
      have := Int.mul_le_mul_of_nonneg_right (bi_01 (Nat.beq (off D sb sa v t) 2)).2 (by omega : 0 ≤ k - cb D sb sa t)
      rw [Bool.true_and, bi_true (p := true) rfl]; omega
  have k3 := mul_succ_nonneg (k - su fun t => bi (kept D sb sa p k t))
  generalize (su fun t => bi (kept D sb sa p k t)) = N at *
  have e : (k - N) * (k - N + 1) = k * k + k - 2 * (k * N) + (N * N - N) := by grind
  omega
theorem Cor.kc_le (h : Cor R L a b D sb sa c μ τ β p s) {k : Int} (hk : 0 ≤ k) (v : Fin n) : kc D sb sa p k v ≤ k := Int.le_trans (su_le fun _ => bi_le fun r => (Bool.and_eq_true_iff.1 r).1) (h.kept_few hk)
end
/-- `kappa` is at most `k ^ 2 / 2` -/
theorem kappa_le (e k : Nat) : 2 * (kappa e k : Int) ≤ k * k := by exact_mod_cast kappa_half e k
end BookCrossing.Stable
