import BookCrossing.Few.Edge
import BookCrossing.Few.Few
/-!
# At most one vertex is missing in every group

Then the value of a wrong edge between opposite groups is never negative, and it is almost as large as a group unless the edge belongs to the first or last vertices of two groups next to groups with a missing vertex.
So the number of crossings is at least the one of the construction, up to a constant (`Few.none`), and in most cases exactly (`Few.zero`).
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem corner_eq (a b h0 h1 e1 e2 : Int) : corner a b h0 h1 e1 e2 = b * (e2 + 1) + a * (h1 + 1) + h1 * e2 + e1 * h0 - 1 := by unfold corner; grind
theorem mul_np {x y : Int} (hx : x ≤ 0) (hy : y ≤ 0) : 0 ≤ x * y := Int.mul_nonneg_of_nonpos_of_nonpos hx hy
/-- the value of a corner if at most one vertex is missing in every group -/
theorem corner_one {a b h0 h1 e1 e2 μ : Int} (hμ : 1 ≤ μ) (ha : μ ≤ a) (hb : μ ≤ b) (h1' : -1 ≤ h1) (h1'' : h1 ≤ 0) (e2' : -1 ≤ e2) (e2'' : e2 ≤ 0) (h0' : h0 ≤ 0) (e1' : e1 ≤ 0) :
    0 ≤ corner a b h0 h1 e1 e2 ∧ (h1 = -1 ∧ e2 = -1 ∨ μ - 1 ≤ corner a b h0 h1 e1 e2) := by
  rw [corner_eq]
  have q := mul_np e1' h0'
  rcases (by omega : h1 = 0 ∨ h1 = -1) with rfl | rfl <;> rcases (by omega : e2 = 0 ∨ e2 = -1) with rfl | rfl <;> omega

/-- the influence of the wrong edges to neighbouring groups on the value of a wrong edge between opposite groups -/
theorem influence {L a : Nat} (hL : 10000 ≤ L) (ha : 10000 ≤ a) : ∃ s : Int, 0 ≤ s ∧ 4 * (a : Int) ≤ s * L ∧ 100 * s ≤ a := by
  have t1 := Int.mul_ediv_add_emod (4 * (a : Int)) L
  have t3 := Int.emod_lt_of_pos (4 * (a : Int)) (by omega : 0 < (L : Int))
  have t0 : 0 ≤ 4 * (a : Int) / L := Int.ediv_nonneg (by omega) (by omega)
  have t2 := Int.emod_nonneg (4 * (a : Int)) (by omega : (L : Int) ≠ 0)
  have t4 := Int.mul_le_mul_of_nonneg_right (by omega : (10000 : Int) ≤ L) t0
  refine ⟨4 * (a : Int) / L + 1, by omega, ?_, by omega⟩
  rw [Int.add_mul, Int.one_mul, Int.mul_comm _ (L : Int)]; omega

section
variable {m n L a b : Nat} {C : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- the numbers of missing vertices -/
theorem sqd_one {n b : Nat} {J : Fin n → Nat} (hJ : ∀ w, J w < 3) (h : excess J b = 0) (e : ∀ j, j < 3 → -1 ≤ dev J b j) : sqd J b - (3 * b - n) = 0 := by
  have s := dev_sum hJ b
  have key : ∀ j, j < 3 → dev J b j * dev J b j = -dev J b j := fun j hj => by
    have := e j hj
    have := dev_neg h hj
    rcases (by omega : dev J b j = 0 ∨ dev J b j = -1) with r | r <;> rw [r] <;> rfl
  unfold sqd
  rw [key 0 (by decide), key 1 (by decide), key 2 (by decide)]; omega

/-- **The values of the wrong edges** if at most one vertex is missing in every group -/
theorem Few.values (h : Few C L a b D sb sa) (hL : 10000 ≤ L) (ha : 10000 ≤ a) (hb : 10000 ≤ b) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2)
    (ei : ∀ i, i < 3 → -1 ≤ dev (ga sa) a i) (ej : ∀ j, j < 3 → -1 ≤ dev (gb sb) b j) {μ : Int} (hμ : 1 ≤ μ) (μa : μ ≤ a) (μb : μ ≤ b) :
    (∀ q p, OL (gb sb) (ga sa) (off D sb sa) q p = true → 0 ≤ GL a b D sb sa q p ∧
      ((lf (LB D sb) q = 0 ∧ lf (LA D sa) p = 0 ∧ dev (gb sb) b (pl (gb sb q) 1) = -1 ∧ dev (ga sa) a (pl (gb sb q) 2) = -1) ∨ μ - 1 ≤ GL a b D sb sa q p)) ∧
    ∀ q p, OR (gb sb) (ga sa) (off D sb sa) q p = true → 0 ≤ GR a b D sb sa q p ∧
      ((rg (LB D sb) q = 0 ∧ rg (LA D sa) p = 0 ∧ dev (gb sb) b (pl (gb sb q) 2) = -1 ∧ dev (ga sa) a (gb sb q) = -1) ∨ μ - 1 ≤ GR a b D sb sa q p) := by
  obtain ⟨s, s0, s1, s2⟩ := influence hL ha
  obtain ⟨s', s0', s1', s2'⟩ := influence hL hb
  have e0 := fun j (hj : j < 3) => dev_neg h.hX hj
  have h0 := fun j (hj : j < 3) => dev_neg h.hY hj
  refine ⟨fun q p r => ?_, fun q p r => ?_⟩
  · have k := corner_one hμ μa μb (ej _ (pl_lt (gb sb q) 1)) (h0 _ (pl_lt (gb sb q) 1)) (ei _ (pl_lt (gb sb q) 2)) (e0 _ (pl_lt (gb sb q) 2)) (h0 _ (gb_lt sb q)) (e0 _ (pl_lt (gb sb q) 1))
    rcases h.near.GL_ge (by omega) hm2 hn2 (by omega) (by omega) h.hX h.hY s0 s0' s1 s1' (G := μ - 1) (by omega) (by omega) (by omega) (by omega) (by omega) q p r with x | x
    · exact ⟨by omega, k.2.imp (fun y => ⟨x.1, x.2.1, y⟩) fun y => by omega⟩
    · exact ⟨by omega, Or.inr (by omega)⟩
  · have k := corner_one hμ μa μb (ej _ (pl_lt (gb sb q) 2)) (h0 _ (pl_lt (gb sb q) 2)) (ei _ (gb_lt sb q)) (e0 _ (gb_lt sb q)) (h0 _ (gb_lt sb q)) (e0 _ (pl_lt (gb sb q) 1))
    rcases h.near.GR_ge (by omega) hm2 hn2 (by omega) (by omega) h.hX h.hY s0 s0' s1 s1' (G := μ - 1) (by omega) (by omega) (by omega) (by omega) (by omega) q p r with x | x
    · exact ⟨by omega, k.2.imp (fun y => ⟨x.1, x.2.1, y⟩) fun y => by omega⟩
    · exact ⟨by omega, Or.inr (by omega)⟩

/-- **At most one vertex is missing in every group**: a lower bound up to a constant -/
theorem Few.none (h : Few C L a b D sb sa) (hL : 10000 ≤ L) (ha : 10000 ≤ a) (hb : 10000 ≤ b) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2)
    (ei : ∀ i, i < 3 → -1 ≤ dev (ga sa) a i) (ej : ∀ j, j < 3 → -1 ≤ dev (gb sb) b j) : tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D + KC C := by
  have v := h.values hL ha hb hm2 hn2 ei ej (μ := 1) (Int.le_refl 1) (by omega) (by omega)
  have t := h.near.total_few hm2 hn2 h.hX h.hY h.hM h.hI
  have sl := slack_nonneg (D := D) h.hX h.hY
  have v1 : 0 ≤ su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * GL a b D sb sa q p := su_nonneg fun q => su_nonneg fun p => bi_mul_nonneg fun r => (v.1 q p r).1
  have v2 : 0 ≤ su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * GR a b D sb sa q p := su_nonneg fun q => su_nonneg fun p => bi_mul_nonneg fun r => (v.2 q p r).1
  omega

/-- **No better drawings than the construction**, if only one wrong edge of each type can be cheap: only at the first vertices of `B_j` and `A_{j+1}` and at the last ones of `B_{j+2}` and `A_j` -/
theorem Few.zero (h : Few C L a b D sb sa) (hL : 10000 ≤ L) (ha : 10000 ≤ a) (hb : 10000 ≤ b) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2)
    (ei : ∀ i, i < 3 → -1 ≤ dev (ga sa) a i) (ej : ∀ j, j < 3 → -1 ≤ dev (gb sb) b j) {j : Nat} (hj : j < 3)
    (one : ∀ i j', i < 3 → j' < 3 → dev (ga sa) a i = -1 → dev (gb sb) b j' = -1 → j' = pl j 1) (ka : KC C ≤ 4 * (a - 1)) (kb : KC C ≤ 4 * (b - 1)) :
    tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D := by
  obtain ⟨μ, μa, μb, μ1⟩ : ∃ μ : Int, μ ≤ a ∧ μ ≤ b ∧ (μ = a ∨ μ = b) := by
    rcases Int.le_total (a : Int) b with r | r
    · exact ⟨a, Int.le_refl _, r, Or.inl rfl⟩
    · exact ⟨b, r, Int.le_refl _, Or.inr rfl⟩
  have ob := ord_b (D := D) h.near.rb
  have oa := ord_a (D := D) h.near.ra
  have v := h.values hL ha hb hm2 hn2 ei ej (μ := μ) (by omega) μa μb
  have sl := slack_nonneg (D := D) h.hX h.hY
  have p1 : ∀ q p, 0 ≤ bi (OL (gb sb) (ga sa) (off D sb sa) q p) * GL a b D sb sa q p := fun q p => bi_mul_nonneg fun r => (v.1 q p r).1
  have p2 : ∀ q p, 0 ≤ bi (OR (gb sb) (ga sa) (off D sb sa) q p) * GR a b D sb sa q p := fun q p => bi_mul_nonneg fun r => (v.2 q p r).1
  have v1 := su_nonneg fun q => su_nonneg (p1 q)
  have v2 := su_nonneg fun q => su_nonneg (p2 q)
  have eL : pl (pl j 1) 2 = j := (by decide : ∀ j, j < 3 → pl (pl j 1) 2 = j) j hj
  have back : ∀ i, i < 3 → pl i 1 = pl j 1 → i = j := (by decide : ∀ j, j < 3 → ∀ i, i < 3 → pl i 1 = pl j 1 → i = j) j hj
  have back2 : ∀ i, i < 3 → pl i 2 = pl j 1 → i = pl j 2 := (by decide : ∀ j, j < 3 → ∀ i, i < 3 → pl i 2 = pl j 1 → i = pl j 2) j hj
  by_cases H : (∀ q p, OL (gb sb) (ga sa) (off D sb sa) q p = true → lf (LB D sb) q = 0 ∧ lf (LA D sa) p = 0 ∧ gb sb q = j) ∧
      ∀ q p, OR (gb sb) (ga sa) (off D sb sa) q p = true → rg (LB D sb) q = 0 ∧ rg (LA D sa) p = 0 ∧ gb sb q = pl j 2
  · -- at most one wrong edge of each type
    obtain ⟨sL, sR⟩ := H
    have z1 : ct (OL (gb sb) (ga sa) (off D sb sa)) ≤ 1 := one_corner ob oa _ j (pl j 1) fun q p r => ⟨(sL q p r).1, (sL q p r).2.1, (sL q p r).2.2, by rw [ol_iff r, (sL q p r).2.2]⟩
    have z2 : ct (OR (gb sb) (ga sa) (off D sb sa)) ≤ 1 := one_corner ob.rev oa.rev _ (pl j 2) (pl (pl j 2) 1) fun q p r => ⟨(sR q p r).1, (sR q p r).2.1, (sR q p r).2.2, by rw [or_iff r, (sR q p r).2.2]⟩
    have t := h.near.total_eq h.hI
    rw [sqd_one h.near.ga_lt h.hX ei, Int.zero_mul, Int.add_zero] at t
    have er : errors a b D sb sa ≤ 0 := by
      have r1 := over_one (R := LB D sb) (fun v => Int.le_trans (eb_ct (OL (gb sb) (ga sa) (off D sb sa)) v) z1) fun w => pos_nonneg (lam (gb sb) (ga sa) (off D sb sa) w + dev (ga sa) a (pl (gb sb w) 1))
      have r2 := over_one (R := fun v w => LB D sb w v) (fun v => Int.le_trans (eb_ct (OR (gb sb) (ga sa) (off D sb sa)) v) z2) fun v => pos_nonneg (rho (gb sb) (ga sa) (off D sb sa) v + dev (ga sa) a (pl (gb sb v) 1))
      have r3 := over_one (R := LA D sa) (fun v => Int.le_trans (ea_ct (OL (gb sb) (ga sa) (off D sb sa)) v) z1) fun t => pos_nonneg (sig (gb sb) (ga sa) (off D sb sa) t + dev (gb sb) b (pl (ga sa t) 2))
      have r4 := over_one (R := fun s t => LA D sa t s) (fun v => Int.le_trans (ea_ct (OR (gb sb) (ga sa) (off D sb sa)) v) z2) fun s => pos_nonneg (mu (gb sb) (ga sa) (off D sb sa) s + dev (gb sb) b (pl (ga sa s) 2))
      unfold errors; omega
    have fL : ∀ q p, OL (gb sb) (ga sa) (off D sb sa) q p = true → off D sb sa q p = 2 := fun q p r => beq_iff.1 (Bool.and_eq_true_iff.1 r).2
    have fR : ∀ q p, OR (gb sb) (ga sa) (off D sb sa) q p = true → off D sb sa q p = 1 := fun q p r => beq_iff.1 (Bool.and_eq_true_iff.1 r).2
    have sp : ∀ q p, OP D sb sa q p = true → OL (gb sb) (ga sa) (off D sb sa) q p = true ∨ OR (gb sb) (ga sa) (off D sb sa) q p = true := fun q p r => by
      have k := op_types (D := D) (sb := sb) (sa := sa) q p
      rw [bi_true r] at k
      cases e : OL (gb sb) (ga sa) (off D sb sa) q p
      · cases e' : OR (gb sb) (ga sa) (off D sb sa) q p
        · rw [bi_false e, bi_false e'] at k; exact absurd k (by decide)
        · exact Or.inr rfl
      · exact Or.inl rfl
    have dx : Q4 (fun v w s t => bi (DX D sb sa v s w t)) = 0 := su_zero fun v => su_zero fun w => su_zero fun s => su_zero fun t => by
      refine bi_false (Bool.eq_false_iff.2 fun r => ?_)
      obtain ⟨r1, r2, r3, r4, r5⟩ := dx_op r
      rcases sp v s r1 with e1 | e1 <;> rcases sp w t r2 with e2 | e2
      · exact r3 ((sL v s e1).2.2.trans (sL w t e2).2.2.symm)
      · exact r4 ⟨fL v s e1, fR w t e2, by rw [(sL v s e1).2.2, (sR w t e2).2.2]⟩
      · exact r5 ⟨fR v s e1, fL w t e2, by rw [(sR v s e1).2.2, (sL w t e2).2.2]⟩
      · exact r3 ((sR v s e1).2.2.trans (sR w t e2).2.2.symm)
    have dp : 0 ≤ Q4 fun v w s t => bi (DP D sb sa v s w t) := su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
    rw [dx] at t
    omega
  · -- an expensive edge
    have t := h.near.total_few hm2 hn2 h.hX h.hY h.hM h.hI
    have big : μ - 1 ≤ (su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * GL a b D sb sa q p) + su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * GR a b D sb sa q p := by
      by_cases x : ∃ q p, OL (gb sb) (ga sa) (off D sb sa) q p = true ∧ μ - 1 ≤ GL a b D sb sa q p
      · obtain ⟨q, p, r, x⟩ := x
        have k := su_ge2 p1 q p
        rw [bi_true r, Int.one_mul] at k; omega
      · by_cases y : ∃ q p, OR (gb sb) (ga sa) (off D sb sa) q p = true ∧ μ - 1 ≤ GR a b D sb sa q p
        · obtain ⟨q, p, r, y⟩ := y
          have k := su_ge2 p2 q p
          rw [bi_true r, Int.one_mul] at k; omega
        · refine absurd ⟨fun q p r => ?_, fun q p r => ?_⟩ H
          · obtain ⟨k1, k2, k3, k4⟩ := (v.1 q p r).2.resolve_right fun k => x ⟨q, p, r, k⟩
            exact ⟨k1, k2, back _ (gb_lt sb q) (one _ _ (pl_lt _ _) (pl_lt _ _) k4 k3)⟩
          · obtain ⟨k1, k2, k3, k4⟩ := (v.2 q p r).2.resolve_right fun k => y ⟨q, p, r, k⟩
            exact ⟨k1, k2, back2 _ (gb_lt sb q) (one _ _ (gb_lt sb q) (pl_lt _ _) k4 k3)⟩
    omega
end
end BookCrossing.Stable
