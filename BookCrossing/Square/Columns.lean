import BookCrossing.Square.Count
/-!
# Both corners together

The two corners share the words of the vertices of `B_{c+2}`. The vertices of `B_{c+2}` with cells at one corner have no cells at the other one, and the typical vertices of `B_{c+2}` have no cells at all. So all costs can be counted separately (`Cor.columns`).
`Cor.two_corners` is the exact bound for what all cells save.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

/-- `10 ^ 24` -/
local notation "𝓔" => (1000000000000000000000000 : Int)

section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int} {p s : Fin m}
theorem Cor.mir_SP (h : Cor R L a b D sb sa c μ τ β p s) : SP (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) a b (2 - c) = SP D sb sa a b c := by
  have hN := h.near
  have hc := h.hc
  have ix := mir_index hc
  have h2 : 2 - c < 3 := by omega
  unfold SP
  have e1 : SQR (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) + SQR (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (pl (2 - c) 1) + SQR (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (pl (2 - c) 2) =
      SQL D sb sa 2 + SQL D sb sa 1 + SQL D sb sa 0 := by
    rw [rot3 (SQR (Stable.mir D) (fun v => 6 - sb v) fun s => 6 - sa s) h2, mir_SQR hN (by decide : 0 < 3), mir_SQR hN (by decide : 1 < 3), mir_SQR hN (by decide : 2 < 3)]
  have e2 : SQL (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) + SQL (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (pl (2 - c) 1) + SQL (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (pl (2 - c) 2) =
      SQR D sb sa 2 + SQR D sb sa 1 + SQR D sb sa 0 := by
    rw [rot3 (SQL (Stable.mir D) (fun v => 6 - sb v) fun s => 6 - sa s) h2, mir_SQL hN (by decide : 0 < 3), mir_SQL hN (by decide : 1 < 3), mir_SQL hN (by decide : 2 < 3)]
  have e3 : SXA (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) b (2 - c) + SXA (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) b (pl (2 - c) 1) + SXA (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) b (pl (2 - c) 2) =
      SXA D sb sa b 2 + SXA D sb sa b 1 + SXA D sb sa b 0 := by
    rw [rot3 (SXA (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) b) h2, mir_SXA hN (by decide : 0 < 3), mir_SXA hN (by decide : 1 < 3), mir_SXA hN (by decide : 2 < 3)]
  have f1 := rot3 (SQR D sb sa) hc
  have f2 := rot3 (SQL D sb sa) hc
  have f3 := rot3 (SXA D sb sa b) hc
  rw [mir_SXB hN (pl_lt _ _), ix.2.2.1]
  omega
/-- the additional crossings of two vertices of `B_{c+2}` with `A_{c+1}` -/
def SLW (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (v w : Fin n) : Int := su fun s => su fun t => bi (SL D sb sa v w s t) + bi (SL2 D sb sa v w s t)
theorem SLW_nonneg (v w : Fin n) : 0 ≤ SLW D sb sa v w := su_nonneg fun _ => su_nonneg fun _ => Int.add_nonneg (bi_nonneg _) (bi_nonneg _)
/-- what two vertices of `B_{c+2}` cost -/
def KV (a : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (v w : Fin n) : Int := XB D sb sa a v w + 4 * SRW D sb sa v w + 4 * SLW D sb sa v w
theorem KV_nonneg (v w : Fin n) : 0 ≤ KV a D sb sa v w := by
  have := XB_nonneg (D := D) (sb := sb) (sa := sa) (a := a) v w
  have := SRW_nonneg (D := D) (sb := sb) (sa := sa) v w
  have := SLW_nonneg (D := D) (sb := sb) (sa := sa) v w
  unfold KV; omega
/-- all pairs of vertices of `B_{c+2}` -/
theorem Cor.KV_sum (h : Cor R L a b D sb sa c μ τ β p s) : (su fun v => su fun w => bi (LB D sb v w && Nat.beq (gb sb v) (pl c 2)) * KV a D sb sa v w) ≤ SXB D sb sa a (pl c 2) + 4 * SQR D sb sa (pl c 2) + 4 * SQL D sb sa (pl c 1) := by
  have hc := h.hc
  have e4 : 4 * SQR D sb sa (pl c 2) = su fun v => su fun w => 4 * su fun s => su fun t => bi (Nat.beq (gb sb v) (pl c 2)) * (bi (SR D sb sa v w s t) + bi (SR2 D sb sa v w s t)) := by
    unfold SQR Q4
    rw [← su_smul]; exact su_congr fun v => (su_smul _ _).symm
  have e5 : 4 * SQL D sb sa (pl c 1) = su fun v => su fun w => 4 * su fun s => su fun t => bi (Nat.beq (ga sa s) (pl c 1)) * (bi (SL D sb sa v w s t) + bi (SL2 D sb sa v w s t)) := by
    unfold SQL Q4
    rw [← su_smul]; exact su_congr fun v => (su_smul _ _).symm
  rw [e4, e5]
  unfold SXB
  rw [← su_add, ← su_add]
  refine su_le fun v => ?_
  rw [← su_add, ← su_add]
  refine su_le fun w => ?_
  have k1 : bi (LB D sb v w && Nat.beq (gb sb v) (pl c 2)) * SRW D sb sa v w ≤ su fun s => su fun t => bi (Nat.beq (gb sb v) (pl c 2)) * (bi (SR D sb sa v w s t) + bi (SR2 D sb sa v w s t)) := by
    unfold SRW
    rw [← su_smul]
    refine su_le fun s => ?_
    rw [← su_smul]
    exact su_le fun t => Int.mul_le_mul_of_nonneg_right (bi_le fun r => (Bool.and_eq_true_iff.1 r).2) (Int.add_nonneg (bi_nonneg _) (bi_nonneg _))
  have k2 : bi (LB D sb v w && Nat.beq (gb sb v) (pl c 2)) * SLW D sb sa v w ≤ su fun s => su fun t => bi (Nat.beq (ga sa s) (pl c 1)) * (bi (SL D sb sa v w s t) + bi (SL2 D sb sa v w s t)) := by
    unfold SLW
    rw [← su_smul]
    refine su_le fun s => ?_
    rw [← su_smul]
    refine su_le fun t => ?_
    cases r : SL D sb sa v w s t
    · have r2 : SL2 D sb sa v w s t = false := by unfold SL2; rw [r]; rfl
      rw [r2]; simp only [bi_false (p := false) rfl, Int.add_zero, Int.mul_zero]; exact Int.le_refl _
    · refine Int.mul_le_mul_of_nonneg_right (bi_le fun q => ?_) (Int.add_nonneg (bi_nonneg _) (bi_nonneg _))
      have q := beq_iff.1 (Bool.and_eq_true_iff.1 q).2
      unfold SL nL at r
      simp only [Bool.and_eq_true, beq_iff] at r
      have r1 := r.1.1
      have g := h.near.ga_lt s
      have e : pl (ga sa s) 1 = (ga sa s + 1) % 3 := rfl
      have e1 : pl c 1 = (c + 1) % 3 := rfl
      have e2 : pl c 2 = (c + 2) % 3 := rfl
      rw [beq_iff]; omega
  have e6 : bi (LB D sb v w && Nat.beq (gb sb v) (pl c 2)) * XB D sb sa a v w = bi (LB D sb v w) * (bi (Nat.beq (gb sb v) (pl c 2)) * XB D sb sa a v w) := by rw [bi_and, Int.mul_assoc]
  unfold KV
  rw [Int.mul_add, Int.mul_add, e6, Int.mul_left_comm (bi (LB D sb v w && Nat.beq (gb sb v) (pl c 2))) 4 (SRW D sb sa v w), Int.mul_left_comm (bi (LB D sb v w && Nat.beq (gb sb v) (pl c 2))) 4 (SLW D sb sa v w)]
  omega
/-- the pair `y`, `v` in one of the two orders -/
def KU (a : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (y v : Fin n) : Int := bi (LB D sb y v) * KV a D sb sa y v + bi (LB D sb v y) * KV a D sb sa v y
theorem KU_nonneg (y v : Fin n) : 0 ≤ KU a D sb sa y v := Int.add_nonneg (Int.mul_nonneg (bi_nonneg _) (KV_nonneg _ _)) (Int.mul_nonneg (bi_nonneg _) (KV_nonneg _ _))
theorem CT_le (y v : Fin n) : CT a D sb sa y v ≤ KU a D sb sa y v := by
  have k : ∀ y v, XB D sb sa a y v + 4 * SV D sb sa y v ≤ KV a D sb sa y v := fun y v => by
    have k1 : SV D sb sa y v ≤ SRW D sb sa y v := su_le fun s => su_le fun t => by have := bi_nonneg (SR2 D sb sa y v s t); omega
    have := SLW_nonneg (D := D) (sb := sb) (sa := sa) y v
    unfold KV; omega
  exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left (k y v) (bi_nonneg _)) (Int.mul_le_mul_of_nonneg_left (k v y) (bi_nonneg _))

/-! ## The mirror image -/
theorem mir_SRW (h : Close L a b D sb sa) (v w : Fin n) : SRW (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) v w = SLW D sb sa w v := by
  unfold SRW SLW
  rw [su_comm fun s t => bi (SL D sb sa w v s t) + bi (SL2 D sb sa w v s t)]
  exact su_congr fun s => su_congr fun t => by rw [mir_SR h, mir_SR2 h]
theorem mir_SLW (h : Close L a b D sb sa) (v w : Fin n) : SLW (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) v w = SRW D sb sa w v := by
  unfold SRW SLW
  rw [su_comm fun s t => bi (SR D sb sa w v s t) + bi (SR2 D sb sa w v s t)]
  exact su_congr fun s => su_congr fun t => by rw [mir_SL h, mir_SL2 h]
theorem mir_KU (h : Close L a b D sb sa) (y v : Fin n) : KU a (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) y v = KU a D sb sa y v := by
  have k : ∀ y v, bi (LB (mir D) (fun v => 6 - sb v) y v) * KV a (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) y v = bi (LB D sb v y) * KV a D sb sa v y := fun y v => by
    rw [mir_LB h]
    refine bi_mul_congr fun r => ?_
    unfold KV
    rw [mir_XB h r, mir_SRW h, mir_SLW h]; omega
  unfold KU
  rw [k, k, Int.add_comm]
theorem mir_PZ (h : Close L a b D sb sa) (z : Fin n → Bool) : PZ a (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) z = su fun v => su fun w => bi (LB D sb v w && (z v && z w)) * (XB D sb sa a v w + 4 * SLW D sb sa v w) := by
  unfold PZ
  rw [su_comm fun v w => bi (LB D sb v w && (z v && z w)) * (XB D sb sa a v w + 4 * SLW D sb sa v w)]
  refine su_congr fun v => su_congr fun w => ?_
  rw [mir_LB h, Bool.and_comm (z v)]
  refine bi_mul_congr fun r => ?_
  rw [mir_XB h (Bool.and_eq_true_iff.1 r).1, mir_SRW h]
theorem mir_wrL (h : Close L a b D sb sa) (v : Fin n) : wrL (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) p v = wrR D sb sa p v := su_congr fun t => by
  rw [mir_LA h, mir_ga h, mir_gb h, mir_off h]
  exact congrArg (_ * ·) (congrArg bi (mir_kinds ⟨gb sb v, gb_lt sb v⟩ ⟨ga sa t, h.ga_lt t⟩ ⟨off D sb sa v t, off_lt D sb sa v t⟩).2.2.2.2.2.1)
theorem mir_two (hN : Close L a b D sb sa) (hc : c < 3) (v : Fin n) : Nat.beq (gb (fun v => 6 - sb v) v) (pl (2 - c) 2) = Nat.beq (gb sb v) (pl c 2) := bool_congr (by
  rw [mir_gb hN]
  have := gb_lt sb v
  have e1 : pl c 2 = (c + 2) % 3 := rfl
  have e2 : pl (2 - c) 2 = (2 - c + 2) % 3 := rfl
  rw [beq_iff, beq_iff]; omega)
theorem mir_typ (hN : Close L a b D sb sa) (hc : c < 3) (v : Fin n) : typ (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) s p v = typ D sb sa c p s v := by
  unfold typ
  rw [mir_wrR hN, mir_wrL hN, mir_two hN hc, Bool.and_comm (decide (wrL D sb sa s v = 0))]

/-! ## The vertices with cells -/
/-- typical vertices have no cells -/
theorem Cor.typ_kc (h : Cor R L a b D sb sa c μ τ β p s) {k : Int} {v : Fin n} (r : typ D sb sa c p s v = true) : kc D sb sa p k v = 0 := su_zero fun t => bi_false (Bool.eq_false_iff.2 fun q => by
  unfold typ at r
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff] at r
  have q := Bool.and_eq_true_iff.1 q
  have pt := (kept_iff.1 q.1).1
  have := wrR_zero r.2.1 pt ((h.grp_after pt).trans r.1.symm)
  rw [this] at q
  exact Bool.noConfusion q.2)
theorem Cor.kc_rho (h : Cor R L a b D sb sa c μ τ β p s) {k : Int} {v : Fin n} (jv : gb sb v = pl c 2) : kc D sb sa p k v ≤ rho' (gb sb) (ga sa) (off D sb sa) v := su_le fun t => bi_le fun q => by
  have q := Bool.and_eq_true_iff.1 q
  exact Bool.and_eq_true_iff.2 ⟨beq_iff.2 ((h.grp_after (kept_iff.1 q.1).1).trans jv.symm), q.2⟩
/-- the vertices in `zone` have no cells at the other corner -/
theorem Cor.zone_kc (h : Cor R L a b D sb sa c μ τ β p s) {l : Int} {v : Fin n} (r : zone D sb sa c v = true) : kc (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s l v = 0 := by
  obtain ⟨r1, _, r3⟩ := zone_iff.1 r
  have k := h.mir.kc_rho (k := l) (v := v) (beq_iff.1 ((mir_two h.near h.hc v).trans (beq_iff.2 r1)))
  rw [(mir_b h.near v).2.1, r3] at k
  have := kc_nonneg (D := Stable.mir D) (sb := fun v => 6 - sb v) (sa := fun s => 6 - sa s) (p := s) l v
  omega
/-- a vertex with a cell pays for each typical vertex, or it is in `zone` -/
theorem Cor.pay_kc (h : Cor R L a b D sb sa c μ τ β p s) {k : Int} {y v : Fin n} (jy : gb sb y = pl c 2) (ky : 1 ≤ kc D sb sa p k y) (tv : typ D sb sa c p s v = true) :
    4 ≤ KU a D sb sa y v ∨ (xr (gb sb) (ga sa) (off D sb sa) v = 0 ∧ zone D sb sa c y = true) := by
  obtain ⟨t, ht⟩ := su_exists ky
  have ht := Bool.and_eq_true_iff.1 ht
  rcases h.pay jy (kept_iff.1 ht.1).1 (beq_iff.1 ht.2) tv with g | g
  · exact Or.inl (Int.le_trans g (CT_le y v))
  · exact Or.inr ⟨g.1, zone_iff.2 ⟨jy, g.2.1, g.2.2⟩⟩
/-- **All pairs of vertices of `B_{c+2}`** can be counted separately: the pairs in `z1`, the pairs in `z2`, and the pairs with one vertex in `B` and one vertex in `T`. -/
theorem Cor.columns (h : Cor R L a b D sb sa c μ τ β p s) {z1 z2 B T : Fin n → Bool} (h1 : ∀ v, T v = true → z1 v = false ∧ z2 v = false ∧ B v = false) (h2 : ∀ v, z1 v = true → z2 v = false)
    (j1 : ∀ v, z1 v = true → gb sb v = pl c 2) (j2 : ∀ v, z2 v = true → gb sb v = pl c 2) (jT : ∀ v, T v = true → gb sb v = pl c 2) :
    PZ a D sb sa z1 + PZ a (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) z2 + (su fun y => bi (B y) * su fun v => bi (T v) * KU a D sb sa y v) ≤
      SXB D sb sa a (pl c 2) + 4 * SQR D sb sa (pl c 2) + 4 * SQL D sb sa (pl c 1) := by
  have ob := ord_b (D := D) h.near.rb
  refine Int.le_trans ?_ h.KV_sum
  have e1 : (su fun y => bi (B y) * su fun v => bi (T v) * KU a D sb sa y v) = su fun v => su fun w => bi (LB D sb v w) * ((bi (B v) * bi (T w) + bi (B w) * bi (T v)) * KV a D sb sa v w) := by
    have e2 : (su fun y => bi (B y) * su fun v => bi (T v) * KU a D sb sa y v) = (su fun y => su fun v => bi (LB D sb y v) * (bi (B y) * bi (T v) * KV a D sb sa y v)) + su fun y => su fun v => bi (LB D sb v y) * (bi (B y) * bi (T v) * KV a D sb sa v y) := by
      rw [← su_add]
      refine su_congr fun y => ?_
      rw [← su_smul, ← su_add]
      refine su_congr fun v => ?_
      unfold KU; grind
    rw [e2, su_comm fun y v => bi (LB D sb v y) * (bi (B y) * bi (T v) * KV a D sb sa v y), ← su_add]
    refine su_congr fun v => ?_
    rw [← su_add]
    refine su_congr fun w => ?_
    grind
  rw [e1, mir_PZ h.near]
  unfold PZ
  rw [← su_add, ← su_add]
  refine su_le fun v => ?_
  rw [← su_add, ← su_add]
  refine su_le fun w => ?_
  have n1 := XB_nonneg (D := D) (sb := sb) (sa := sa) (a := a) v w
  have n2 := SRW_nonneg (D := D) (sb := sb) (sa := sa) v w
  have n3 := SLW_nonneg (D := D) (sb := sb) (sa := sa) v w
  have n4 := KV_nonneg (D := D) (sb := sb) (sa := sa) (a := a) v w
  cases r : LB D sb v w
  · simp only [Bool.false_and, bi_false (p := false) rfl, Int.zero_mul]; omega
  · have g := ob.grp v w r
    have two : ∀ x y : Bool, 0 ≤ bi x * bi y := fun x y => Int.mul_nonneg (bi_nonneg _) (bi_nonneg _)
    cases t1 : T v
    · cases t2 : T w
      · simp only [bi_false (p := false) rfl, bi_true (p := true) rfl, Bool.true_and, Int.mul_zero, Int.zero_mul, Int.add_zero]
        cases q1 : (z1 v && z1 w)
        · cases q2 : (z2 v && z2 w)
          · simp only [bi_false (p := false) rfl, Int.zero_mul, Int.add_zero]; exact Int.mul_nonneg (bi_nonneg _) n4
          · rw [j2 v (Bool.and_eq_true_iff.1 q2).1, Nat.beq_refl]
            simp only [bi_false (p := false) rfl, bi_true (p := true) rfl, Int.zero_mul, Int.one_mul, Int.zero_add]
            unfold KV; omega
        · have q1 := Bool.and_eq_true_iff.1 q1
          rw [h2 v q1.1, j1 v q1.1, Nat.beq_refl]
          simp only [Bool.false_and, bi_false (p := false) rfl, bi_true (p := true) rfl, Int.zero_mul, Int.one_mul, Int.add_zero]
          unfold KV; omega
      · obtain ⟨g1, g2, g3⟩ := h1 w t2
        rw [g1, g2, g3, g.trans (jT w t2), Nat.beq_refl]
        simp only [Bool.and_false, Bool.true_and, bi_false (p := false) rfl, bi_true (p := true) rfl, Int.zero_mul, Int.mul_zero, Int.mul_one, Int.one_mul, Int.add_zero, Int.zero_add]
        have := Int.mul_le_mul_of_nonneg_right (bi_01 (B v)).2 n4
        omega
    · obtain ⟨g1, g2, g3⟩ := h1 v t1
      rw [g1, g2, g3, jT v t1, Nat.beq_refl]
      simp only [Bool.false_and, Bool.and_false, Bool.true_and, bi_false (p := false) rfl, bi_true (p := true) rfl, Int.zero_mul, Int.mul_one, Int.one_mul, Int.add_zero, Int.zero_add]
      have := Int.mul_le_mul_of_nonneg_right (bi_01 (B w)).2 n4
      omega
end
end BookCrossing.Stable
