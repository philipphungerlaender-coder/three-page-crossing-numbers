import BookCrossing.Square.Side
import BookCrossing.Square.Star
/-!
# All vertices of `A_{c+2}` at one corner

`Cor.corner_low` adds what the late vertices pay, and what the vertices with a wrong edge to `B_c` and the vertices of `B_{c+2}` outside `zone` save at most.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int} {p s : Fin m}
/-- the number of pairs of vertices of `A_{c+2}` whose first vertex has no wrong edge to `B_c`; the second one is after `p`, and it has no wrong edge to `B_c` or many of these vertices are before it -/
def PC (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (p : Fin m) (k : Int) : Int := su fun t => bi (LA D sa p t && (cln D sb sa t || decide (k < 2 * cb D sb sa t))) * cb D sb sa t
/-- the vertices with a wrong edge to `B_c` for which only few vertices are before them -/
def UC (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (c : Nat) (k : Int) : Int := su fun t => bi (Nat.beq (ga sa t) (pl c 2) && (!cln D sb sa t && decide (2 * cb D sb sa t ≤ k)))
/-- what the cells of `v` save in the first rows -/
def kw (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (p : Fin m) (k : Int) (v : Fin n) : Int := su fun t => bi (kept D sb sa p k t && Nat.beq (off D sb sa v t) 2) * (k - cb D sb sa t)
/-- the cells outside `zone` in the first rows -/
def BC (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (c : Nat) (p : Fin m) (k : Int) : Int := su fun v => bi (Nat.beq (gb sb v) (pl c 2) && !zone D sb sa c v) * kw D sb sa p k v
/-- the other vertices with a wrong edge to `B_c` that have less than `k` vertices without such an edge before them -/
def LE (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (p : Fin m) (k : Int) : Int := su fun t => bi (LA D sa p t && (!cln D sb sa t && (decide (cb D sb sa t < k) && decide (k < 2 * cb D sb sa t)))) * cb D sb sa t

/-- the late vertices pay for their cells -/
theorem Cor.late (h : Cor R L a b D sb sa c μ τ β p s) {k : Int} (hk : 0 ≤ k) {t : Fin m} (it : ga sa t = pl c 2) (l : k ≤ cb D sb sa t) :
    4 * (k * sig (gb sb) (ga sa) (off D sb sa) t) + 2 * (vq μ τ β * cb D sb sa t) ≤ AA b D sb sa t + 4 * (k * pos (τ - β)) := by
  have oa := ord_a (D := D) h.near.ra
  have ey := edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) t
  have k1 : cb D sb sa t * (2 * vq μ τ β + 4 * pos (sig (gb sb) (ga sa) (off D sb sa) t - pos (τ - β))) ≤ AA b D sb sa t := by
    unfold cb AA
    rw [← su_smul']
    refine su_le fun s => ?_
    rw [bi_and, Int.mul_assoc]
    refine bi_mul_le fun r => ?_
    cases q : cln D sb sa s
    · rw [bi_false (p := false) rfl, Int.zero_mul]; exact XA_nonneg _ _
    · rw [bi_true (p := true) rfl, Int.one_mul, h.XA_cln r ((oa.grp s t r).trans it) (of_decide_eq_true q)]
      exact late_num ey.2.2.1 ey.2.2.2
  have k2 := Int.mul_le_mul_of_nonneg_right l (pos_nonneg (sig (gb sb) (ga sa) (off D sb sa) t - pos (τ - β)))
  have k3 := Int.mul_le_mul_of_nonneg_left (by unfold pos; omega : sig (gb sb) (ga sa) (off D sb sa) t ≤ pos (sig (gb sb) (ga sa) (off D sb sa) t - pos (τ - β)) + pos (τ - β)) hk
  have e : cb D sb sa t * (2 * vq μ τ β + 4 * pos (sig (gb sb) (ga sa) (off D sb sa) t - pos (τ - β))) = 2 * (vq μ τ β * cb D sb sa t) + 4 * (cb D sb sa t * pos (sig (gb sb) (ga sa) (off D sb sa) t - pos (τ - β))) := by grind
  rw [e] at k1
  rw [Int.mul_add] at k3
  omega
/-- the same if there are more than `k / 2` vertices before; if the two groups at this corner have the same size, this costs one crossing for each of them -/
theorem Cor.late_half (h : Cor R L a b D sb sa c μ τ β p s) {k : Int} (hk : 0 ≤ k) {t : Fin m} (it : ga sa t = pl c 2) (l : k ≤ 2 * cb D sb sa t) :
    4 * (k * sig (gb sb) (ga sa) (off D sb sa) t) + 2 * (vq μ τ β * cb D sb sa t) ≤ AA b D sb sa t + 4 * (k * pos (τ - β)) + 4 * (bi (decide (τ = β)) * cb D sb sa t) := by
  have oa := ord_a (D := D) h.near.ra
  have ey := edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) t
  have k1 : cb D sb sa t * (2 * vq μ τ β + 8 * pos (sig (gb sb) (ga sa) (off D sb sa) t - pos (τ - β)) - 4 * bi (decide (τ = β))) ≤ AA b D sb sa t := by
    unfold cb AA
    rw [← su_smul']
    refine su_le fun s => ?_
    rw [bi_and, Int.mul_assoc]
    refine bi_mul_le fun r => ?_
    cases q : cln D sb sa s
    · rw [bi_false (p := false) rfl, Int.zero_mul]; exact XA_nonneg _ _
    · rw [bi_true (p := true) rfl, Int.one_mul, h.XA_cln r ((oa.grp s t r).trans it) (of_decide_eq_true q)]
      have := late_two (μ := μ) (τ := τ) (β := β) ey.2.2.1 ey.2.2.2
      omega
  have k2 := Int.mul_le_mul_of_nonneg_right l (pos_nonneg (sig (gb sb) (ga sa) (off D sb sa) t - pos (τ - β)))
  have k3 := Int.mul_le_mul_of_nonneg_left (by unfold pos; omega : sig (gb sb) (ga sa) (off D sb sa) t ≤ pos (sig (gb sb) (ga sa) (off D sb sa) t - pos (τ - β)) + pos (τ - β)) hk
  have e : cb D sb sa t * (2 * vq μ τ β + 8 * pos (sig (gb sb) (ga sa) (off D sb sa) t - pos (τ - β)) - 4 * bi (decide (τ = β))) =
      2 * (vq μ τ β * cb D sb sa t) + 4 * (2 * cb D sb sa t * pos (sig (gb sb) (ga sa) (off D sb sa) t - pos (τ - β))) - 4 * (bi (decide (τ = β)) * cb D sb sa t) := by grind
  rw [e] at k1
  rw [Int.mul_add] at k3
  omega
/-- the numbers for a vertex that is not late -/
theorem early_num {k h y b A : Int} (hk : 0 ≤ k) (kb : 100 * (k * k) ≤ 67 * b) (hb : 1000 * (h * h) ≤ b) (hy : y ≤ pos (y - h) + h) (k1 : 2 * (pos (y - h) * (pos (y - h) + 1)) ≤ A) : 4 * (k * y) ≤ A + 2 * b := by
  have p0 := pos_nonneg (y - h)
  generalize pos (y - h) = X at *
  have m1 := Int.mul_le_mul_of_nonneg_left hy hk
  have q1 := mul_self_nonneg (X - k)
  have q2 := mul_self_nonneg (k - 10 * h)
  have q3 := mul_self_nonneg h
  have e1 : (X - k) * (X - k) = X * X - 2 * (k * X) + k * k := by grind
  have e2 : (k - 10 * h) * (k - 10 * h) = k * k - 20 * (k * h) + 100 * (h * h) := by grind
  have e3 : X * (X + 1) = X * X + X := by grind
  rw [Int.mul_add] at m1
  omega
/-- **One corner.** The terms on the right side belong to the words of `A_{c+2}`, the pairs in `zone`, the sizes of the groups, the bonus, the vertices with a wrong edge to `B_c`, and the other vertices of `B_{c+2}` with cells. -/
theorem Cor.corner_low (h : Cor R L a b D sb sa c μ τ β p s) {k : Int} (hk : 0 ≤ k) (kb : 100 * (k * k) ≤ 67 * b) (hτ : 1000 * (pos τ * pos τ) ≤ b) {K e : Nat} (hK : (K : Int) = k) (he : (e : Int) = pos (β - τ)) :
    ∃ x : Int, (x = 0 ∨ (x = 4 * (kappa e K : Nat) ∧ ∃ v, zc D sb sa c p k v = true)) ∧
      4 * (k * NL D sb sa p) + 2 * (vq μ τ β * PC D sb sa p k) ≤ SXA D sb sa b (pl c 2) + PZ a D sb sa (zc D sb sa c p k) + 4 * (k * pos (τ - β) * (a - 1)) + x + 2 * (b * UC D sb sa c k) + 4 * BC D sb sa c p k
        + 4 * (bi (decide (τ = β)) * LE D sb sa p k) := by
  have hN := h.near
  have ob := ord_b (D := D) hN.rb
  have oa := ord_a (D := D) hN.ra
  obtain ⟨S, hS⟩ : ∃ S : Int, S = su fun t => bi (kept D sb sa p k t) * rowc (zc D sb sa c p k) (off D sb sa) 2 t := ⟨_, rfl⟩
  have k0 := h.kept_sum hk kb hτ hK he hS
  have b0 : (0 : Int) ≤ b := by omega
  -- every vertex
  have key : ∀ t, bi (LA D sa p t) * (4 * (k * sig (gb sb) (ga sa) (off D sb sa) t)) + 2 * (vq μ τ β * (bi (LA D sa p t && (cln D sb sa t || decide (k < 2 * cb D sb sa t))) * cb D sb sa t)) ≤
      bi (Nat.beq (ga sa t) (pl c 2)) * AA b D sb sa t - bi (kept D sb sa p k t) * AA b D sb sa t + (4 * (k * (bi (kept D sb sa p k t) * sig (gb sb) (ga sa) (off D sb sa) t)) + 2 * (vq μ τ β * (bi (kept D sb sa p k t) * cb D sb sa t)))
        + 4 * (k * pos (τ - β) * (bi (LA D sa p t) - bi (kept D sb sa p k t))) + 2 * (b * bi (LA D sa p t && (!cln D sb sa t && decide (2 * cb D sb sa t ≤ k))))
        + 4 * (bi (decide (τ = β)) * (bi (LA D sa p t && (!cln D sb sa t && (decide (cb D sb sa t < k) && decide (k < 2 * cb D sb sa t)))) * cb D sb sa t)) := fun t => by
    have n1 := AA_nonneg (D := D) (sb := sb) (sa := sa) (b := b) t
    have n4 := Int.mul_nonneg hk (pos_nonneg (τ - β))
    have n5 := cb_nonneg (D := D) (sb := sb) (sa := sa) t
    have n6 := Int.mul_nonneg (vq_nonneg μ τ β) n5
    have n7 := Int.mul_nonneg (bi_nonneg (decide (τ = β))) n5
    cases r : LA D sa p t
    · have r2 : kept D sb sa p k t = false := by unfold kept; rw [r]; rfl
      have := Int.mul_nonneg (bi_nonneg (Nat.beq (ga sa t) (pl c 2))) n1
      rw [r2]
      simp only [bi_false (p := false) rfl, Bool.false_and, Int.zero_mul, Int.mul_zero, Int.sub_zero, Int.add_zero]
      omega
    · have it := h.grp_after r
      rw [it, Nat.beq_refl]
      cases q : kept D sb sa p k t
      · simp only [bi_false (p := false) rfl, bi_true (p := true) rfl, Bool.true_and, Int.zero_mul, Int.one_mul, Int.mul_one, Int.mul_zero, Int.sub_zero, Int.add_zero]
        by_cases g : k ≤ cb D sb sa t
        · have l1 := h.late hk it g
          have m1 := Int.mul_le_mul_of_nonneg_left (by have := Int.mul_le_mul_of_nonneg_right (bi_01 (cln D sb sa t || decide (k < 2 * cb D sb sa t))).2 n5; omega : bi (cln D sb sa t || decide (k < 2 * cb D sb sa t)) * cb D sb sa t ≤ cb D sb sa t) (vq_nonneg μ τ β)
          have := Int.mul_nonneg b0 (bi_nonneg (!cln D sb sa t && decide (2 * cb D sb sa t ≤ k)))
          have := Int.mul_nonneg (bi_nonneg (decide (τ = β))) (Int.mul_nonneg (bi_nonneg (!cln D sb sa t && (decide (cb D sb sa t < k) && decide (k < 2 * cb D sb sa t)))) n5)
          omega
        · have q2 : cln D sb sa t = false := by
            refine Bool.eq_false_iff.2 fun q3 => ?_
            unfold kept at q
            rw [r, q3, decide_eq_true (by omega)] at q
            exact Bool.noConfusion q
          rw [q2]
          by_cases g2 : 2 * cb D sb sa t ≤ k
          · rw [decide_eq_true g2, decide_eq_false (by omega : ¬k < 2 * cb D sb sa t)]
            simp only [Bool.or_false, Bool.not_false, Bool.and_false, Bool.and_true, bi_false (p := false) rfl, bi_true (p := true) rfl, Int.zero_mul, Int.mul_zero, Int.mul_one, Int.add_zero]
            have k1 : 2 * (pos (sig (gb sb) (ga sa) (off D sb sa) t - τ) * (pos (sig (gb sb) (ga sa) (off D sb sa) t - τ) + 1)) ≤ AA b D sb sa t := by
              refine Int.le_trans (h.XA_low r h.hp) ?_
              have := su_ge (F := fun s => bi (LA D sa s t) * XA D sb sa b s t) (fun s => Int.mul_nonneg (bi_nonneg _) (XA_nonneg _ _)) p
              rw [r, bi_true (p := true) rfl, Int.one_mul] at this
              exact this
            have ey := edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) t
            have k2 := early_num (k := k) (h := pos τ) (y := sig (gb sb) (ga sa) (off D sb sa) t) (A := AA b D sb sa t) (b := b) hk kb hτ (by unfold pos; omega) (by
              refine Int.le_trans ?_ k1
              have hm : pos (sig (gb sb) (ga sa) (off D sb sa) t - pos τ) ≤ pos (sig (gb sb) (ga sa) (off D sb sa) t - τ) := by unfold pos; omega
              have := Int.mul_le_mul hm (by omega : pos (sig (gb sb) (ga sa) (off D sb sa) t - pos τ) + 1 ≤ pos (sig (gb sb) (ga sa) (off D sb sa) t - τ) + 1) (by have := pos_nonneg (sig (gb sb) (ga sa) (off D sb sa) t - pos τ); omega) (pos_nonneg _)
              omega)
            omega
          · have l1 := h.late_half hk it (by omega)
            rw [decide_eq_false g2, decide_eq_true (by omega : k < 2 * cb D sb sa t), decide_eq_true (by omega : cb D sb sa t < k)]
            simp only [Bool.or_true, Bool.not_false, Bool.and_false, Bool.and_true, bi_false (p := false) rfl, bi_true (p := true) rfl, Int.one_mul, Int.mul_zero, Int.add_zero]
            omega
      · have q' := kept_iff.1 q
        have q2 : cln D sb sa t = true := decide_eq_true q'.2.2
        rw [q2]
        simp only [bi_true (p := true) rfl, Bool.true_and, Bool.true_or, Bool.not_true, Bool.false_and, bi_false (p := false) rfl, Int.one_mul, Int.sub_self, Int.mul_zero, Int.zero_mul, Int.zero_add, Int.add_zero]
        omega
  have k1 := su_le key
  -- the cells that are not in `zone`
  have k2 : (su fun t => bi (kept D sb sa p k t) * ((k - cb D sb sa t) * oth D sb sa c p k (pos (τ - β)) t)) ≤ BC D sb sa c p k := by
    have e2 : BC D sb sa c p k = su fun t => su fun v => bi (Nat.beq (gb sb v) (pl c 2) && !zone D sb sa c v) * (bi (kept D sb sa p k t && Nat.beq (off D sb sa v t) 2) * (k - cb D sb sa t)) := by
      rw [su_comm fun t v => bi (Nat.beq (gb sb v) (pl c 2) && !zone D sb sa c v) * (bi (kept D sb sa p k t && Nat.beq (off D sb sa v t) 2) * (k - cb D sb sa t))]
      exact su_congr fun v => (su_smul _ _).symm
    rw [e2]
    refine su_le fun t => ?_
    cases q : kept D sb sa p k t
    · rw [bi_false (p := false) rfl, Int.zero_mul]
      exact su_nonneg fun v => by rw [Bool.false_and, bi_false (p := false) rfl, Int.zero_mul, Int.mul_zero]; exact Int.le_refl _
    · have q' := kept_iff.1 q
      have it := h.grp_after q'.1
      have k3 : sig (gb sb) (ga sa) (off D sb sa) t ≤ rowc (zc D sb sa c p k) (off D sb sa) 2 t + su fun v => bi (Nat.beq (gb sb v) (pl c 2) && !zone D sb sa c v) * bi (Nat.beq (off D sb sa v t) 2) := by
        unfold sig rowc
        rw [← su_add]
        refine su_le fun v => ?_
        rw [it]
        cases e1 : Nat.beq (gb sb v) (pl c 2)
        · exact Int.add_nonneg (bi_nonneg _) (Int.mul_nonneg (bi_nonneg _) (bi_nonneg _))
        · cases e2 : Nat.beq (off D sb sa v t) 2
          · exact Int.add_nonneg (bi_nonneg _) (Int.mul_nonneg (bi_nonneg _) (bi_nonneg _))
          · cases e3 : zone D sb sa c v
            · have := bi_nonneg (zc D sb sa c p k v && true)
              rw [show bi (true && !false) = 1 from rfl, show bi (true && true) = 1 from rfl, bi_true (p := true) rfl]; omega
            · have e4 : zc D sb sa c p k v = true := zc_iff.2 ⟨e3, ex_su (P := fun t => kept D sb sa p k t && Nat.beq (off D sb sa v t) 2) (w := t) (by rw [q, e2]; rfl)⟩
              rw [e4]; decide
      have rl := (rowc_le (D := D) (sa := sa) (z := zc D sb sa c p k) (fun v r => (zone_iff.1 (zc_iff.1 r).1).1) it).1
      have k4 : oth D sb sa c p k (pos (τ - β)) t ≤ su fun v => bi (Nat.beq (gb sb v) (pl c 2) && !zone D sb sa c v) * bi (Nat.beq (off D sb sa v t) 2) := by
        unfold oth pos; omega
      rw [bi_true (p := true) rfl, Int.one_mul]
      refine Int.le_trans (Int.mul_le_mul_of_nonneg_left k4 (by omega)) (Int.le_of_eq ?_)
      rw [← su_smul]
      exact su_congr fun v => by rw [Bool.true_and]; grind
  -- the sums
  have e1 : (su fun t => bi (LA D sa p t) * (4 * (k * sig (gb sb) (ga sa) (off D sb sa) t))) = 4 * (k * NL D sb sa p) := by
    unfold NL
    rw [← su_smul, ← su_smul]
    exact su_congr fun t => by grind
  have e3 : (su fun t => bi (LA D sa p t)) = a - 1 := h.rest
  rw [su_add, e1, su_smul, su_smul, su_add, su_add, su_add, su_add, su_sub, AA_sum hN, su_add, su_smul, su_smul, su_smul, su_smul, su_smul, su_smul, su_sub, e3, su_smul, su_smul, su_smul, su_smul, Int.mul_sub (k * pos (τ - β))] at k1
  -- the vertices with a wrong edge to `B_c`
  have u1 : (su fun t => bi (LA D sa p t && (!cln D sb sa t && decide (2 * cb D sb sa t ≤ k)))) + bi (!cln D sb sa p) ≤ UC D sb sa c k := by
    have cp : cb D sb sa p = 0 := by
      have k1 : cb D sb sa p ≤ lf (LA D sa) p := su_le fun u => bi_le fun q => (Bool.and_eq_true_iff.1 q).1
      have := cb_nonneg (D := D) (sb := sb) (sa := sa) p
      have := h.lp; omega
    unfold UC
    rw [← su_eq p fun t => bi (!cln D sb sa t), ← su_add]
    refine su_le fun t => ?_
    by_cases g : p = t
    · subst g
      rw [oa.irr, h.hp, Nat.beq_refl, cp, decide_eq_true (by omega : 2 * (0 : Int) ≤ k), decide_eq_true rfl]
      cases cln D sb sa p <;> decide
    · rw [decide_eq_false g, bi_false (p := false) rfl, Int.zero_mul, Int.add_zero]
      refine bi_le fun q => ?_
      have q := Bool.and_eq_true_iff.1 q
      exact Bool.and_eq_true_iff.2 ⟨beq_iff.2 (h.grp_after q.1), q.2⟩
  have u2 := Int.mul_le_mul_of_nonneg_left u1 b0
  rw [Int.mul_add] at u2
  have e5 := Int.mul_comm (b : Int) (bi (!cln D sb sa p))
  have e6 : bi (!cln D sb sa p) * (2 * (b : Int)) = 2 * (bi (!cln D sb sa p) * b) := Int.mul_left_comm _ _ _
  have k1 : 4 * (k * NL D sb sa p) + 2 * (vq μ τ β * PC D sb sa p k) ≤ _ := k1
  have eL : (su fun t => bi (LA D sa p t && (!cln D sb sa t && (decide (cb D sb sa t < k) && decide (k < 2 * cb D sb sa t)))) * cb D sb sa t) = LE D sb sa p k := rfl
  rw [eL] at k1
  rw [e6] at k0
  by_cases g : cln D sb sa p = true ∧ 1 ≤ S
  · refine ⟨4 * (kappa e K : Nat), Or.inr ⟨rfl, ?_⟩, ?_⟩
    · -- there is a cell in `zone`
      by_cases H : ∃ v, zc D sb sa c p k v = true
      · exact H
      · exfalso
        have : S = 0 := by
          rw [hS]
          refine su_zero fun t => ?_
          rw [show rowc (zc D sb sa c p k) (off D sb sa) 2 t = 0 from su_zero fun v => bi_false (by rw [Bool.eq_false_iff.2 fun e => H ⟨v, e⟩]; rfl), Int.mul_zero]
        omega
    · rw [g.1, decide_eq_true g.2] at k0
      rw [g.1] at u2 e5
      simp only [bi_true (p := true) rfl, Bool.not_true, bi_false (p := false) rfl, Int.one_mul, Int.zero_mul, Int.mul_zero, Int.add_zero] at k0 u2 e5
      omega
  · refine ⟨0, Or.inl rfl, ?_⟩
    have z : bi (cln D sb sa p) * (bi (decide (1 ≤ S)) * (4 * (kappa e K : Nat))) = 0 := by
      cases q : cln D sb sa p
      · exact Int.zero_mul _
      · rw [decide_eq_false fun e => g ⟨q, e⟩, bi_false (p := false) rfl, Int.zero_mul, Int.mul_zero]
    rw [z] at k0
    omega
end
end BookCrossing.Stable
