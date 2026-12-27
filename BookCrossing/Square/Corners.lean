import BookCrossing.Square.Count
import BookCrossing.Wide.Columns
/-!
# What all cells save

`Cor3.two_corners` is an exact bound for what the cells at both corners save, for arbitrary sizes of the groups `B_c`, `B_{c+1}`, `B_{c+2}`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

/-- `10 ^ 24` -/
local notation "𝓔" => (1000000000000000000000000 : Int)

section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int} {p s : Fin m}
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
theorem Cor3.pay_kc (h : Cor3 R L a b D sb sa c μ τ β p s) {k : Int} {y v : Fin n} (jy : gb sb y = pl c 2) (ky : 1 ≤ kc D sb sa p k y) (tv : typ D sb sa c p s v = true) :
    4 ≤ KU a D sb sa y v ∨ (xr (gb sb) (ga sa) (off D sb sa) v = 0 ∧ zone D sb sa c y = true) := by
  obtain ⟨t, ht⟩ := su_exists ky
  have ht := Bool.and_eq_true_iff.1 ht
  rcases h.pay jy (kept_iff.1 ht.1).1 (beq_iff.1 ht.2) tv (h.hI y) (h.hI v) with g | g
  · exact Or.inl (Int.le_trans g (CT_le y v))
  · exact Or.inr ⟨g.1, zone_iff.2 ⟨jy, g.2.1, g.2.2⟩⟩
/-- the vertices outside `zone` with cells -/
theorem Cor3.bc_le (h : Cor3 R L a b D sb sa c μ τ β p s) {k : Int} (_hk : 0 ≤ k) : 4 * BC D sb sa c p k ≤ su fun y => bi (zb D sb sa c p k y) * (2 * (k * k + k)) := by
  unfold BC
  rw [← su_smul]
  refine su_le fun v => ?_
  have k0 := kc_nonneg (D := D) (sb := sb) (sa := sa) (p := p) k v
  have k1 := h.kw_le (k := k) v
  unfold zb
  cases Nat.beq (gb sb v) (pl c 2) && !zone D sb sa c v
  · simp only [bi_false (p := false) rfl, Bool.false_and, Int.zero_mul, Int.mul_zero]; exact Int.le_refl _
  · rw [bi_true (p := true) rfl, Int.one_mul, Bool.true_and]
    by_cases g : 1 ≤ kc D sb sa p k v
    · rw [decide_eq_true g, bi_true (p := true) rfl, Int.one_mul]
      omega
    · -- there are no cells
      have z : kw D sb sa p k v = 0 := su_zero fun t => by
        cases q : (kept D sb sa p k t && Nat.beq (off D sb sa v t) 2)
        · exact Int.zero_mul _
        · exact absurd (ex_su (P := fun t => kept D sb sa p k t && Nat.beq (off D sb sa v t) 2) q) g
      rw [decide_eq_false g, bi_false (p := false) rfl, Int.zero_mul, z, Int.mul_zero]; exact Int.le_refl _
/-- few vertices of `B_{c+2}` have no wrong edge to a neighbouring group -/
theorem Cor.few_free (h : Cor R L a b D sb sa c μ τ β p s) :
    10 * (su fun v => bi (Nat.beq (gb sb v) (pl c 2) && (decide (xr (gb sb) (ga sa) (off D sb sa) v = 0) && decide (xl (gb sb) (ga sa) (off D sb sa) v = 0)))) ≤ b := by
  have hN := h.near
  have ob := ord_b (D := D) hN.rb
  have z := h.drw.reg.sizes
  have r2 := h.drw.reg.few
  have T := h.drw.surplus_le
  obtain ⟨S, hSd⟩ : ∃ S : Fin n → Bool, S = fun v => Nat.beq (gb sb v) (pl c 2) && (decide (xr (gb sb) (ga sa) (off D sb sa) v = 0) && decide (xl (gb sb) (ga sa) (off D sb sa) v = 0)) := ⟨_, rfl⟩
  have pr := pairs_in ob S (pl c 2) fun v r => by rw [hSd] at r; exact beq_iff.1 (Bool.and_eq_true_iff.1 r).1
  have u : 4 * (su fun v => su fun w => bi (LB D sb v w) * bi (S v && S w)) ≤ SXB D sb sa a (pl c 2) := by
    unfold SXB
    rw [← su_smul]
    refine su_le fun v => ?_
    rw [← su_smul]
    refine su_le fun w => ?_
    rw [Int.mul_left_comm]
    refine bi_mul_le fun r => ?_
    cases e : (S v && S w)
    · exact Int.mul_nonneg (bi_nonneg _) (XB_nonneg _ _)
    · rw [hSd] at e
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff] at e
      have z1 := no_edges.1 e.1.2.1
      have z2 := no_edges.2 e.2.2.2
      rw [e.1.1, Nat.beq_refl, bi_true (p := true) rfl, h.XB2 r e.1.1, z1.1, z1.2, z2.1, z2.2]
      decide
  have s1 := sxb_le (b := b) hN (pl_lt c 2)
  have z2 := Int.mul_le_mul_of_nonneg_left (by omega : 𝓔 * R ≤ b) (by omega : 0 ≤ (b : Int))
  have z4 := mul_self_nonneg (b : Int)
  rw [Int.mul_left_comm] at z2
  have fp := few_pairs (by omega) pr u (by omega : 100 * SXB D sb sa a (pl c 2) ≤ b * b)
  rw [hSd] at fp
  exact fp
/-- the vertices that pay for all typical vertices -/
theorem Cor3.pay_typ (h : Cor3 R L a b D sb sa c μ τ β p s) {k l : Int} {y : Fin n} (r : zb D sb sa c p k y = true ∨ zb (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) s l y = true) :
    352 * (b : Int) ≤ 100 * su fun v => bi (typ D sb sa c p s v) * KU a D sb sa y v := by
  have k1 := h.typ_many
  have k2 : 4 * (su fun v => bi (typ D sb sa c p s v)) ≤ su fun v => bi (typ D sb sa c p s v) * KU a D sb sa y v := by
    rw [← su_smul]
    refine su_le fun v => ?_
    rw [Int.mul_comm]
    refine bi_mul_le fun tv => ?_
    rcases r with r | r
    · unfold zb at r
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff, Bool.not_eq_true'] at r
      rcases h.pay_kc r.1.1 r.2 tv with g | g
      · exact g
      · rw [g.2] at r; exact absurd r.1.2 (by decide)
    · unfold zb at r
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff, Bool.not_eq_true'] at r
      rcases h.mir.pay_kc r.1.1 r.2 ((mir_typ h.near h.hc v).trans tv) with g | g
      · rw [mir_KU h.near] at g; exact g
      · rw [g.2] at r; exact absurd r.1.2 (by decide)
  omega
/-- **If there are cells in both zones**, one vertex of each kind pays for almost all typical vertices. -/
theorem Cor3.pay_both (h : Cor3 R L a b D sb sa c μ τ β p s) {k l : Int} {y y' : Fin n} (r : zc D sb sa c p k y = true) (r' : zc (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) s l y' = true) :
    312 * (b : Int) ≤ 100 * ((su fun v => bi (typ D sb sa c p s v) * KU a D sb sa y v) + su fun v => bi (typ D sb sa c p s v) * KU a D sb sa y' v) := by
  have k1 := h.typ_many
  have k3 := h.few_free
  have r := zc_iff.1 r
  have r' := zc_iff.1 r'
  have k2 : 4 * (su fun v => bi (typ D sb sa c p s v)) ≤ ((su fun v => bi (typ D sb sa c p s v) * KU a D sb sa y v) + su fun v => bi (typ D sb sa c p s v) * KU a D sb sa y' v)
      + 4 * su fun v => bi (Nat.beq (gb sb v) (pl c 2) && (decide (xr (gb sb) (ga sa) (off D sb sa) v = 0) && decide (xl (gb sb) (ga sa) (off D sb sa) v = 0))) := by
    rw [← su_smul, ← su_smul, ← su_add, ← su_add]
    refine su_le fun v => ?_
    have n1 := KU_nonneg (a := a) (D := D) (sb := sb) (sa := sa) y v
    have n2 := KU_nonneg (a := a) (D := D) (sb := sb) (sa := sa) y' v
    have n3 := bi_nonneg (Nat.beq (gb sb v) (pl c 2) && (decide (xr (gb sb) (ga sa) (off D sb sa) v = 0) && decide (xl (gb sb) (ga sa) (off D sb sa) v = 0)))
    cases tv : typ D sb sa c p s v
    · rw [bi_false (p := false) rfl]; omega
    · rw [bi_true (p := true) rfl, Int.one_mul, Int.one_mul]
      rcases h.pay_kc (zone_iff.1 r.1).1 r.2 tv with g | g
      · omega
      · rcases h.mir.pay_kc (zone_iff.1 r'.1).1 r'.2 ((mir_typ h.near h.hc v).trans tv) with g' | g'
        · rw [mir_KU h.near] at g'; omega
        · have jv : Nat.beq (gb sb v) (pl c 2) = true := by unfold typ at tv; exact (Bool.and_eq_true_iff.1 tv).1
          have g1 := g'.1
          rw [(mir_b h.near v).2.2.1] at g1
          rw [jv, decide_eq_true g.1, decide_eq_true g1, show bi (true && (true && true)) = 1 from rfl]; omega
  omega

/-- the numbers for `Cor3.two_corners` -/
theorem max_num {x x' : Int} {u v : Nat} {k b G : Int} (hx : x = 0 ∨ x = 4 * (u : Int)) (hx' : x' = 0 ∨ x' = 4 * (v : Int)) (hu : 2 * (u : Int) ≤ k * k) (kb : 100 * (k * k) ≤ 67 * b)
    (hG : x ≠ 0 → x' ≠ 0 → 312 * b ≤ 100 * G) (hG0 : 0 ≤ G) : x + x' ≤ G + 4 * (max u v : Nat) := by
  have m1 := Nat.le_max_left u v
  have m2 := Nat.le_max_right u v
  rcases hx with e | e <;> rcases hx' with e' | e'
  · omega
  · omega
  · omega
  · by_cases f : x = 0
    · omega
    · by_cases f' : x' = 0
      · omega
      · have := hG f f'
        have := mul_self_nonneg k
        omega
/-- a number is small against its square -/
theorem sq_ge (k : Int) : 200 * k ≤ k * k + 10000 := by
  have := mul_self_nonneg (k - 100)
  have e : (k - 100) * (k - 100) = k * k - 200 * k + 10000 := by grind
  omega
/-- **What the cells at both corners save**: at most the larger one of the two numbers `bonus`, and what the vertices with wrong edges to the other neighbours save. The parts `SQL (pl c 2)` and `SQR (pl c 1)` are not used. -/
theorem Cor3.two_corners (h : Cor3 R L a b D sb sa c μ τ β p s) {k l : Int} (hk : 0 ≤ k) (hl : 0 ≤ l) (kb : 100 * (k * k) ≤ 67 * b) (lb : 100 * (l * l) ≤ 67 * b)
    {K K' e e' : Nat} (hK : (K : Int) = k) (hK' : (K' : Int) = l) (he : (e : Int) = pos (β - τ)) (he' : (e' : Int) = pos (β - μ)) :
    4 * (k * NL D sb sa p) + 4 * (l * NL (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s) + 2 * (vq μ τ β * PC D sb sa p k) + 2 * (vq μ τ β * PC (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s l) + SXA D sb sa b c
        + 4 * SQL D sb sa (pl c 2) + 4 * SQR D sb sa (pl c 1) ≤
      SP D sb sa a b c + 4 * (k * pos (τ - β) * (a - 1)) + 4 * (l * pos (μ - β) * (a - 1)) + 4 * (max (bonus e K) (bonus e' K') : Nat)
        + 2 * (b * UC D sb sa c k) + 2 * (b * UC (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) l)
        + 4 * (bi (decide (τ = β)) * LE D sb sa p k) + 4 * (bi (decide (μ = β)) * LE (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s l) := by
  have hN := h.near
  have hc := h.hc
  have h' := h.mir
  have ix := mir_index hc
  have z := h.drw.reg.sizes
  obtain ⟨H, H0, H3, _, H2⟩ := h.drw.dev_b3 h.r5
  have small : ∀ x : Int, -H ≤ -x ∧ -x ≤ H → 1000 * (pos x * pos x) ≤ b := fun x hx => by
    have := Int.mul_le_mul (by unfold pos; omega : pos x ≤ H) (by unfold pos; omega : pos x ≤ H) (pos_nonneg _) H0
    omega
  have sτ := small τ (by rw [← h.u1]; exact H2 _ (pl_lt c 1))
  have sμ := small μ (by rw [← h.u0]; exact H2 _ hc)
  obtain ⟨x, hx, c1⟩ := h.corner_low hk kb sτ hK he
  obtain ⟨x', hx', c2⟩ := h'.corner_low hl lb sμ hK' he'
  rw [mir_SXA hN (pl_lt _ _), ix.2.1, vq_symm] at c2
  -- the vertices of `B_{c+2}`
  obtain ⟨T, hT⟩ : ∃ T, T = typ D sb sa c p s := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Fin n → Int, G = fun y => su fun v => bi (T v) * KU a D sb sa y v := ⟨_, rfl⟩
  have G0 : ∀ y, 0 ≤ G y := fun y => by rw [hG]; exact su_nonneg fun v => Int.mul_nonneg (bi_nonneg _) (KU_nonneg _ _)
  obtain ⟨B1, hB1⟩ : ∃ B1 : Fin n → Bool, B1 = fun y => zb D sb sa c p k y || zb (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) s l y := ⟨_, rfl⟩
  have tk : ∀ v, T v = true → kc D sb sa p k v = 0 ∧ kc (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s l v = 0 := fun v r => by
    rw [hT] at r
    exact ⟨h.typ_kc r, h'.typ_kc ((mir_typ hN hc v).trans r)⟩
  have zcf : ∀ v, T v = true → zc D sb sa c p k v = false ∧ zc (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) s l v = false ∧ B1 v = false := fun v r => by
    have k0 := tk v r
    refine ⟨?_, ?_, ?_⟩
    · unfold zc; rw [k0.1]; exact Bool.and_false _
    · unfold zc; rw [k0.2]; exact Bool.and_false _
    · rw [hB1]; unfold zb; dsimp only; rw [k0.1, k0.2]
      rw [show decide ((1 : Int) ≤ 0) = false from rfl, Bool.and_false, Bool.and_false]; rfl
  have zd : ∀ v, zc D sb sa c p k v = true → zc (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) s l v = false ∧ B1 v = false := fun v r => by
    have r := zc_iff.1 r
    have k0 := h.zone_kc (l := l) r.1
    refine ⟨?_, ?_⟩
    · unfold zc; rw [k0]; exact Bool.and_false _
    · rw [hB1]; unfold zb; dsimp only; rw [k0, r.1]
      rw [show decide ((1 : Int) ≤ 0) = false from rfl, Bool.and_false]
      cases Nat.beq (gb sb v) (pl c 2) <;> rfl
  have zd' : ∀ v, zc (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) s l v = true → B1 v = false := fun v r => by
    have r := zc_iff.1 r
    have k0 : kc D sb sa p k v = 0 := by
      have j := (zone_iff.1 r.1)
      have k1 := h.kc_rho (k := k) (v := v) (beq_iff.1 ((mir_two hN hc v).symm.trans (beq_iff.2 j.1)))
      have k2 := j.2.2
      rw [(mir_b hN v).2.2.2.2.1] at k2
      have := kc_nonneg (D := D) (sb := sb) (sa := sa) (p := p) k v
      omega
    rw [hB1]; unfold zb; dsimp only; rw [k0, r.1]
    rw [show decide ((1 : Int) ≤ 0) = false from rfl, Bool.and_false, Bool.not_true, Bool.and_false]; rfl
  have zj : ∀ v, zc D sb sa c p k v = true → gb sb v = pl c 2 := fun v r => (zone_iff.1 (zc_iff.1 r).1).1
  have zj' : ∀ v, zc (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) s l v = true → gb sb v = pl c 2 := fun v r =>
    beq_iff.1 ((mir_two hN hc v).symm.trans (beq_iff.2 (zone_iff.1 (zc_iff.1 r).1).1))
  have tj : ∀ v, T v = true → gb sb v = pl c 2 := fun v r => by rw [hT] at r; unfold typ at r; exact beq_iff.1 (Bool.and_eq_true_iff.1 r).1
  -- the vertices outside the zones
  have w1 : 4 * BC D sb sa c p k + 4 * BC (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) s l ≤ su fun y => bi (B1 y) * G y := by
    refine Int.le_trans (Int.add_le_add (h.bc_le hk) (h'.bc_le hl)) ?_
    rw [← su_add]
    refine su_le fun y => ?_
    have q1 := mul_self_nonneg k
    have q2 := mul_self_nonneg l
    have q3 := sq_ge k
    have q4 := sq_ge l
    by_cases g : B1 y = true
    · have k1 := h.pay_typ (k := k) (l := l) (y := y) (by rw [hB1] at g; exact (Bool.or_eq_true_iff).1 g)
      rw [← hT] at k1
      have k1 : 352 * (b : Int) ≤ 100 * G y := by rw [hG]; exact k1
      have k2 := Int.mul_le_mul_of_nonneg_right (bi_01 (zb D sb sa c p k y)).2 (by omega : 0 ≤ 2 * (k * k + k))
      have k3 := Int.mul_le_mul_of_nonneg_right (bi_01 (zb (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) s l y)).2 (by omega : 0 ≤ 2 * (l * l + l))
      rw [g, bi_true (p := true) rfl]; omega
    · have g := Bool.eq_false_iff.2 g
      have g1 : zb D sb sa c p k y = false ∧ zb (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) s l y = false := by rw [hB1] at g; exact Bool.or_eq_false_iff.1 g
      rw [g, g1.1, g1.2, bi_false (p := false) rfl]; omega
  have key : ∃ W : Int, 0 ≤ W ∧ (x ≠ 0 → x' ≠ 0 → 312 * (b : Int) ≤ 100 * W) ∧ PZ a D sb sa (zc D sb sa c p k) + PZ a (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (zc (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) s l) + (su fun y => bi (B1 y) * G y) + W ≤
      SXB D sb sa a (pl c 2) + 4 * SQR D sb sa (pl c 2) + 4 * SQL D sb sa (pl c 1) := by
    by_cases g : (∃ v, zc D sb sa c p k v = true) ∧ ∃ v, zc (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) s l v = true
    · obtain ⟨⟨y, hy⟩, y', hy'⟩ := g
      have ne : y ≠ y' := fun e => by rw [e] at hy; rw [(zd y' hy).1] at hy'; exact Bool.noConfusion hy'
      have k1 := h.pay_both hy hy'
      rw [← hT] at k1
      have k1 : 312 * (b : Int) ≤ 100 * (G y + G y') := by rw [hG]; exact k1
      have cl := h.columns (z1 := zc D sb sa c p k) (z2 := zc (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) s l) (B := fun v => B1 v || (decide (y = v) || decide (y' = v))) (T := T)
        (fun v r => ⟨(zcf v r).1, (zcf v r).2.1, by
          have f1 : y ≠ v := fun e => by rw [← e] at r; rw [(zcf y r).1] at hy; exact Bool.noConfusion hy
          have f2 : y' ≠ v := fun e => by rw [← e] at r; rw [(zcf y' r).2.1] at hy'; exact Bool.noConfusion hy'
          rw [(zcf v r).2.2, decide_eq_false f1, decide_eq_false f2]; rfl⟩) (fun v r => (zd v r).1) zj zj' tj
      have k2 : (su fun v => bi (B1 v) * G v) + (G y + G y') ≤ su fun v => bi (B1 v || (decide (y = v) || decide (y' = v))) * su fun w => bi (T w) * KU a D sb sa v w := by
        rw [← su_eq y G, ← su_eq y' G, ← su_add, ← su_add]
        refine su_le fun v => ?_
        have e : (su fun w => bi (T w) * KU a D sb sa v w) = G v := by rw [hG]
        have g0 := G0 v
        rw [e]
        by_cases f1 : y = v
        · subst f1
          rw [(zd y hy).2, decide_eq_true rfl, decide_eq_false ne.symm]
          simp only [bi_false (p := false) rfl, bi_true (p := true) rfl, show bi (false || (true || false)) = 1 from rfl]; omega
        · by_cases f2 : y' = v
          · subst f2
            rw [zd' y' hy', decide_eq_true rfl, decide_eq_false f1]
            simp only [bi_false (p := false) rfl, bi_true (p := true) rfl, show bi (false || (false || true)) = 1 from rfl]; omega
          · rw [decide_eq_false f1, decide_eq_false f2, Bool.or_false, Bool.or_false, bi_false (p := false) rfl]; omega
      exact ⟨G y + G y', Int.add_nonneg (G0 _) (G0 _), fun _ _ => k1, by omega⟩
    · have cl := h.columns (z1 := zc D sb sa c p k) (z2 := zc (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) s l) (B := B1) (T := T) zcf (fun v r => (zd v r).1) zj zj' tj
      refine ⟨0, Int.le_refl _, fun f1 f2 => ?_, ?_⟩
      · rcases hx with e | e
        · exact absurd e f1
        · rcases hx' with e' | e'
          · exact absurd e' f2
          · exact absurd ⟨e.2, e'.2⟩ g
      · rw [hG]; rw [Int.add_zero]; exact cl
  obtain ⟨W, W0, W1, W2⟩ := key
  have b1 : 2 * (bonus e K : Int) ≤ K * K := by exact_mod_cast bonus_half e K
  rw [hK] at b1
  have mx := max_num (hx.imp id fun e => e.1) (hx'.imp id fun e => e.1) b1 kb W1 W0
  have n1 := SQR_nonneg (D := D) (sb := sb) (sa := sa) c
  have n2 := SQL_nonneg (D := D) (sb := sb) (sa := sa) c
  have e0 : SP D sb sa a b c = SXB D sb sa a (pl c 2) + (SXA D sb sa b c + SXA D sb sa b (pl c 1) + SXA D sb sa b (pl c 2)) +
    4 * ((SQR D sb sa c + SQR D sb sa (pl c 1) + SQR D sb sa (pl c 2)) + (SQL D sb sa c + SQL D sb sa (pl c 1) + SQL D sb sa (pl c 2))) := rfl
  omega
end
end BookCrossing.Stable
