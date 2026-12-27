import BookCrossing.Square.First
/-!
# The sizes of the groups of the second part

`sizes_cases` compares arbitrary sizes `b - μ`, `b - τ`, `b - β` with the best ones. `g` is the number of edges that a vertex of `A` saves, and `2 vq + bm` is the cost of the pairs of vertices of `A`, in units of `a ^ 2 / 4`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

/-- the cost of a pair of vertices of `A_c` if `B_{c+2}` has more than `b` vertices -/
def bm (β : Int) : Int := pos (-β) * (pos (-β) + 1)
theorem bm_nonneg (β : Int) : 0 ≤ bm β := mul_succ_nonneg _
/-- a tangent of the function `x (x - 1)` -/
theorem tangent (x j : Int) : 2 * (j * x) - j * j - j ≤ x * (x - 1) := by
  have h := mul_succ_nonneg (x - j - 1)
  have e : (x - j - 1) * (x - j - 1 + 1) = x * (x - 1) - 2 * (j * x) + j * j + j := by grind
  omega
/-- **All sizes**: the best ones, those with fewer edges that save something, those with a high cost, and the critical ones. `G` is the value of `g` for the best sizes. -/
theorem sizes_cases {μ τ β d G : Int} (hd : μ + τ + β = d) (hG : (d = 0 ∧ G = 0) ∨ (d = 1 ∧ G = 2) ∨ (d = 2 ∧ G = 1)) :
    (0 ≤ μ ∧ μ ≤ β ∧ 0 ≤ τ ∧ τ ≤ β ∧ β ≤ 1) ∨ pos (β - τ) + pos (β - μ) + 1 ≤ G ∨
    (G ≤ pos (β - τ) + pos (β - μ) ∧ (d ≠ 1 → 3 * (pos (β - τ) + pos (β - μ) - G) + 4 ≤ 2 * (2 * vq μ τ β + bm β)) ∧ (d = 1 → 3 * (pos (β - τ) + pos (β - μ) - G) + 2 ≤ 2 * vq μ τ β + bm β)) ∨
    (pos (β - τ) + pos (β - μ) = G + 3 ∧ (d ≠ 1 → 4 ≤ 2 * vq μ τ β + bm β) ∧ (d = 1 → 8 ≤ 2 * vq μ τ β + bm β) ∧ τ < β ∧ μ < β ∧ 1 ≤ β) := by
  have b0 := bm_nonneg β
  have t1 := tangent μ
  have t2 := tangent τ
  have t3 := tangent β
  have m1 := t1 (-3)
  have m2 := t1 (-2)
  have m3 := t1 (-1)
  have m4 := t1 0
  have m5 := t1 1
  have n1 := t2 (-3)
  have n2 := t2 (-2)
  have n3 := t2 (-1)
  have n4 := t2 0
  have n5 := t2 1
  have k1 := t3 0
  have k2 := t3 1
  have k3 := t3 2
  unfold vq
  by_cases g : τ ≤ β <;> by_cases g' : μ ≤ β
  · rw [ite_eq_left ⟨g, g'⟩]
    generalize μ * (μ - 1) = x at *
    generalize τ * (τ - 1) = y at *
    generalize β * (β - 1) = z at *
    unfold pos
    omega
  · rw [ite_eq_right (fun e => g' e.2), ite_eq_left g]
    generalize τ * (τ - 1) = y at *
    unfold pos
    rcases (by omega : β ≤ -1 ∨ β = 0 ∨ 1 ≤ β) with f | f | f <;> omega
  · rw [ite_eq_right (fun e => g e.1), ite_eq_right g, ite_eq_left g']
    generalize μ * (μ - 1) = x at *
    unfold pos
    rcases (by omega : β ≤ -1 ∨ β = 0 ∨ 1 ≤ β) with f | f | f <;> omega
  · rw [ite_eq_right (fun e => g e.1), ite_eq_right g, ite_eq_right g']
    have b1 : β ≤ -1 → 2 ≤ bm β := fun e => by
      have := Int.mul_le_mul (by unfold pos; omega : 1 ≤ pos (-β)) (by unfold pos; omega : 2 ≤ pos (-β) + 1) (by decide) (pos_nonneg _)
      unfold bm; omega
    unfold pos
    omega
/-- many pairs of vertices -/
theorem pairs_num {a q x T N C : Int} (hq : 100 ≤ q) (ha : 100 * q ≤ a) (hx : 0 ≤ x) (h1 : a - 1 ≤ x + T + N) (h2 : 5 * (q * T) ≤ a) (h3 : q * N ≤ 2 * a + q) (hC : x * x - x ≤ C) : (q - 6) * (a * a) ≤ q * C := by
  have k1 := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ q)
  rw [Int.mul_add, Int.mul_add, Int.mul_sub] at k1
  have k2 := Int.mul_le_mul_of_nonneg_left hC (by omega : 0 ≤ q)
  have a2 := Int.mul_le_mul_of_nonneg_right ha (by omega : 0 ≤ a)
  have aa := mul_self_nonneg a
  have e1 : (q - 6) * (a * a) = q * (a * a) - 6 * (a * a) := by grind
  have e2 : 100 * q * a = 100 * (q * a) := Int.mul_assoc _ _ _
  rw [e1]
  rw [e2] at a2
  rcases (by omega : a ≤ x ∨ x ≤ a) with g | g
  · have k3 := Int.mul_le_mul g (by omega : a - 1 ≤ x - 1) (by omega) hx
    have k4 := Int.mul_le_mul_of_nonneg_left k3 (by omega : 0 ≤ q)
    have e3 : q * (a * (a - 1)) = q * (a * a) - q * a := by grind
    have e4 : q * (x * (x - 1)) = q * (x * x - x) := by grind
    rw [e3, e4] at k4
    omega
  · -- `w` vertices are left out
    have w0 : 5 * (q * (a - x)) ≤ 12 * a := by rw [Int.mul_sub]; omega
    have k3 := Int.mul_le_mul_of_nonneg_left w0 (by omega : 0 ≤ a)
    have e3 : a * (5 * (q * (a - x))) = 5 * (q * (a * (a - x))) := by grind
    have e4 : a * (12 * a) = 12 * (a * a) := by grind
    have k4 := Int.mul_nonneg (by omega : 0 ≤ q) (mul_self_nonneg (a - x))
    have e5 : q * ((a - x) * (a - x)) = q * (x * x) - q * (a * a) + 2 * (q * (a * (a - x))) := by grind
    have k5 := Int.mul_le_mul_of_nonneg_left g (by omega : 0 ≤ q)
    rw [e3, e4] at k3
    rw [e5] at k4
    rw [Int.mul_sub] at k2
    omega

section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int} {p s : Fin m}
/-- the words of the vertices of `A_c` -/
theorem Cor.sxa_ge (h : Cor R L a b D sb sa c μ τ β p s) : bm β * ((a - 2) * (a - 3)) ≤ SXA D sb sa b c := by
  have oa := ord_a (D := D) h.near.ra
  have pr := pairs_in oa (fun s => Nat.beq (ga sa s) c) c fun s r => beq_iff.1 r
  have e : (su fun s => bi (Nat.beq (ga sa s) c)) = a - 2 := h.sizes.1
  rw [e] at pr
  have k : (su fun s => su fun t => bi (LA D sa s t) * bi (Nat.beq (ga sa s) c && Nat.beq (ga sa t) c)) * (2 * bm β) ≤ SXA D sb sa b c := by
    unfold SXA
    rw [← su_smul']
    refine su_le fun s => ?_
    rw [← su_smul']
    refine su_le fun t => ?_
    rw [Int.mul_assoc]
    refine bi_mul_le fun r => ?_
    cases q : Nat.beq (ga sa s) c
    · rw [Bool.false_and, bi_false (p := false) rfl, Int.zero_mul, Int.zero_mul]; exact Int.le_refl _
    · have js := beq_iff.1 q
      rw [← oa.grp s t r, q, show bi (true && true) = 1 from rfl, bi_true (p := true) rfl, Int.one_mul, Int.one_mul, h.near.XA_eq r, js, h.u2]
      have es := edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) s
      have et := edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) t
      have k := pos_part (e := -β) (x := mu (gb sb) (ga sa) (off D sb sa) s) (y := sig (gb sb) (ga sa) (off D sb sa) t) es.1
      have k1 := Int.mul_le_mul (by unfold pos; omega : pos (-β) ≤ pos (-β + sig (gb sb) (ga sa) (off D sb sa) t)) (by unfold pos; omega : pos (-β) + 1 ≤ pos (-β + sig (gb sb) (ga sa) (off D sb sa) t) + 1) (by have := pos_nonneg (-β); omega) (pos_nonneg _)
      have n1 := mul_succ_nonneg (dev (gb sb) b c - (sig' (gb sb) (ga sa) (off D sb sa) t + sig (gb sb) (ga sa) (off D sb sa) t) + mu' (gb sb) (ga sa) (off D sb sa) s)
      have n2 := mul_succ_nonneg (dev (gb sb) b (pl c 1) - (mu (gb sb) (ga sa) (off D sb sa) s + mu' (gb sb) (ga sa) (off D sb sa) s) + sig' (gb sb) (ga sa) (off D sb sa) t)
      unfold bm wt3
      omega
  generalize (su fun s => su fun t => bi (LA D sa s t) * bi (Nat.beq (ga sa s) c && Nat.beq (ga sa t) c)) = P at *
  have e2 : ((a : Int) - 2) * (a - 3) = 2 * P := by
    have : ((a : Int) - 2) * (a - 3) = (a - 2) * (a - 2) - (a - 2) := by grind
    omega
  rw [e2]
  refine Int.le_trans (Int.le_of_eq ?_) k
  grind
/-- what is left of the words of `B_{c+1}`, from the mirror image -/
theorem Cor.mir_XT2 (h : Cor R L a b D sb sa c μ τ β p s) : XT (Stable.mir (Stable.mir D)) (fun v => 6 - (6 - sb v)) (fun s => 6 - (6 - sa s)) a (2 - (2 - c)) p = XT D sb sa a c p := by
  have hN := h.near
  have hc := h.hc
  have k := mir_XT (s := p) hN.mir (by omega : 2 - c < 3) (a := a)
  rw [k]
  unfold XT
  refine su_congr fun x => su_congr fun w => ?_
  rw [mir_LB hN, mir_OR hN, (mir_b hN w).2.2.1]
  refine bi_mul_congr fun r => ?_
  rw [mir_XB hN r]
  have e : Nat.beq (gb (fun v => 6 - sb v) x) (2 - c) = Nat.beq (gb sb x) (pl c 1) := bool_congr (by
    rw [mir_gb hN]
    have := gb_lt sb x
    have e1 : pl c 1 = (c + 1) % 3 := rfl
    rw [beq_iff, beq_iff]; omega)
  rw [e]
/-- **All terms together.** Every vertex of `A_{c+2}` with a wrong edge to `B_c`, except for the last one, costs `P1` more, and in the same way for the other corner. -/
theorem Cor.raw (h : Cor R L a b D sb sa c μ τ β p s) {k l q P1 P2 : Int} (hk : k = ct (OS D sb sa p)) (hl : l = ct (OS (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s))
    (kb : 100 * (k * k) ≤ 67 * b) (lb : 100 * (l * l) ≤ 67 * b) (hq : 100 ≤ q) (hL : 2 * q ≤ L) (hS : 5 * (q * SP D sb sa a b c) < a * b)
    {K K' e e' : Nat} (hK : (K : Int) = k) (hK' : (K' : Int) = l) (he : (e : Int) = pos (β - τ)) (he' : (e' : Int) = pos (β - μ)) (p1 : 0 ≤ P1) (p1' : 100 * P1 ≤ b) (p2 : 0 ≤ P2) (p2' : 100 * P2 ≤ b) :
    tri a (3 * a - m) * tri b (3 * b - n) + 4 * ((a - 1) * (k * k + l * l)) - 4 * ((k + l) * b) - 4 * ((a - 1) * (k * pos (β - τ) + l * pos (β - μ))) + 4 * ((k + l) * β) + 4 * (k * l)
        + (2 * (vq μ τ β * PC D sb sa p k) + 2 * (vq μ τ β * PC (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s l) + SXA D sb sa b c)
        + (P1 * DN D sb sa c + P2 * DN (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c)) ≤
      4 * crossings D + (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) + 4 * (max (kappa e K) (kappa e' K') : Nat)
        + 4 * (bi (decide (τ = β)) * LE D sb sa p k) + 4 * (bi (decide (μ = β)) * LE (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s l) := by
  have hN := h.near
  have hc := h.hc
  have ix := mir_index hc
  have z := h.drw.reg.sizes
  obtain ⟨k0, l0, _⟩ := h.kl
  rw [← hk] at k0
  rw [← hl] at l0
  have st := h.star hk hl
  have tw := h.two_corners k0 l0 kb lb hK hK' he he'
  have hS' : 5 * (q * SP (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) a b (2 - c)) < a * b := by rw [h.mir_SP]; exact hS
  -- the vertices with a wrong edge to the other neighbour
  have d1 := h.dirty_pay (by omega : 8 ≤ q) hL hS p1 p1' (fun t => Nat.beq (ga sa t) (pl c 2) && (!cln D sb sa t && decide (2 * cb D sb sa t ≤ k))) fun v r => by
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff] at r
    exact ⟨r.1, r.2.1, h.uc_far hq hL hS k0 kb r.1 r.2.2⟩
  have d2 := h.mir.dirty_pay (by omega : 8 ≤ q) hL hS' p2 p2' (fun t => Nat.beq (ga (fun s => 6 - sa s) t) (pl (2 - c) 2) && (!cln (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) t && decide (2 * cb (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) t ≤ l))) fun v r => by
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff] at r
    exact ⟨r.1, r.2.1, h.mir.uc_far hq hL hS' l0 lb r.1 r.2.2⟩
  have d1 : 2 * (b * UC D sb sa c k) + _ ≤ _ := d1
  have d2 : 2 * (b * UC (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) l) + _ ≤ _ := d2
  rw [mir_SQL hN (pl_lt _ _), ix.2.1, h.mir_XT2] at d2
  -- the sizes
  have f1 : τ - β = pos (τ - β) - pos (β - τ) := by unfold pos; omega
  have f2 : μ - β = pos (μ - β) - pos (β - μ) := by unfold pos; omega
  have e1 : ∀ k σ i u : Int, σ - β = i - u → k * (V0 a b β + σ * (a - 1)) + (a - 1) * (k * k - k) = (a - 1) * (k * k) - k * b + k * i * (a - 1) - (a - 1) * (k * u) + k * β := fun k σ i u r => by
    have : σ = i - u + β := by omega
    subst this
    unfold V0; grind
  have g1 := e1 k τ _ _ f1
  have g2 := e1 l μ _ _ f2
  have e3 : ((a : Int) - 1) * (k * k + l * l) = (a - 1) * (k * k) + (a - 1) * (l * l) := Int.mul_add _ _ _
  have e4 : ((a : Int) - 1) * (k * pos (β - τ) + l * pos (β - μ)) = (a - 1) * (k * pos (β - τ)) + (a - 1) * (l * pos (β - μ)) := Int.mul_add _ _ _
  have e5 : (k + l) * (b : Int) = k * b + l * b := Int.add_mul _ _ _
  have e6 : (k + l) * β = k * β + l * β := Int.add_mul _ _ _
  rw [e3, e4, e5, e6]
  omega
/-- only few vertices of `A_{c+2}` have a wrong edge to `B_c` -/
theorem Cor.dn_small (h : Cor R L a b D sb sa c μ τ β p s) {q : Int} (hq : 100 ≤ q) (hL : 2 * q ≤ L) (hS : 5 * (q * SP D sb sa a b c) < a * b) : 100 * DN D sb sa c ≤ 5 * a := by
  have z := h.drw.reg.sizes
  have t1 := h.tq_small (by omega : 8 ≤ q) hL hS
  have t0 := TQ_nonneg (D := D) (sb := sb) (sa := sa) (a := a) (c := c) q
  have t2 := Int.mul_le_mul_of_nonneg_right hq t0
  have nr := h.near_le (by omega : 8 ≤ q)
  have n1 : 100 * (NE D sa a c q - 1) ≤ 2 * a := by
    rcases (by omega : NE D sa a c q = 0 ∨ 1 ≤ NE D sa a c q) with e | e
    · omega
    · have := Int.mul_le_mul_of_nonneg_right hq (by omega : 0 ≤ NE D sa a c q - 1)
      rw [Int.mul_sub q] at this; omega
  have k : DN D sb sa c ≤ TQ D sb sa a c q + NE D sa a c q := by
    unfold DN TQ NE
    rw [← su_add]
    refine su_le fun t => ?_
    cases Nat.beq (ga sa t) (pl c 2) <;> cases cln D sb sa t <;> cases decide (q * rg (LA D sa) t < (a : Int)) <;> cases decide (1 ≤ rg (LA D sa) t) <;> decide
  omega
/-- what the last vertex of `A_{c+2}` can save if the two groups at this corner have the same size -/
theorem Cor.le_small (h : Cor R L a b D sb sa c μ τ β p s) {k q : Int} (hk : 0 ≤ k) (hq : 100 ≤ q) (hL : 2 * q ≤ L) (hS : 5 * (q * SP D sb sa a b c) < a * b) : ∃ y : Int, 0 ≤ y ∧ y ≤ k ∧ (10 * k ≤ 9 * a → y = 0) ∧ (τ ≠ β → y = 0) ∧
    bi (decide (τ = β)) * LE D sb sa p k ≤ k * DN D sb sa c + y := by
  have z := h.drw.reg.sizes
  have d0 := DN_nonneg (D := D) (sb := sb) (sa := sa) (c := c)
  have d1 := h.dn_small hq hL hS
  have kd := Int.mul_nonneg hk d0
  by_cases g : τ = β
  · obtain ⟨y, y0, y1, y2, y3⟩ := h.le_dn hk
    refine ⟨y, y0, y1, fun e => y2 (by omega), fun e => absurd g e, ?_⟩
    rw [decide_eq_true g, bi_true (p := true) rfl, Int.one_mul]; exact y3
  · refine ⟨0, Int.le_refl _, hk, fun _ => rfl, fun _ => rfl, ?_⟩
    rw [decide_eq_false g, bi_false (p := false) rfl, Int.zero_mul]; omega
/-- **The number of crossings** for arbitrary sizes of the groups of the second part -/
theorem Cor.master (h : Cor R L a b D sb sa c μ τ β p s) {k l q : Int} (hk : k = ct (OS D sb sa p)) (hl : l = ct (OS (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s))
    (kb : 100 * (k * k) ≤ 67 * b) (lb : 100 * (l * l) ≤ 67 * b) (hq : 100 ≤ q) (ha : 100 * q ≤ a) (hL : 2 * q ≤ L) (hS : 5 * (q * SP D sb sa a b c) < a * b)
    {K K' e e' : Nat} (hK : (K : Int) = k) (hK' : (K' : Int) = l) (he : (e : Int) = pos (β - τ)) (he' : (e' : Int) = pos (β - μ)) :
    ∃ P E : Int, 0 ≤ P ∧ (2 * vq μ τ β + bm β) * ((q - 6) * (a * a)) ≤ q * P ∧ 0 ≤ E ∧ E ≤ k + l ∧ (10 * k ≤ 9 * a → 10 * l ≤ 9 * a → E = 0) ∧
      tri a (3 * a - m) * tri b (3 * b - n) + 4 * ((a - 1) * (k * k + l * l)) - 4 * ((k + l) * b) - 4 * ((a - 1) * (k * pos (β - τ) + l * pos (β - μ))) + 4 * ((k + l) * β) + 4 * (k * l) + P ≤
        4 * crossings D + (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) + 4 * (max (kappa e K) (kappa e' K') : Nat) + 4 * E := by
  obtain ⟨k0, l0, kl⟩ := h.kl
  rw [← hk] at k0 kl
  rw [← hl] at l0 kl
  have z := h.drw.reg.sizes
  have r2 := h.drw.reg.few
  have hS' : 5 * (q * SP (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) a b (2 - c)) < a * b := by rw [h.mir_SP]; exact hS
  have st := h.raw hk hl kb lb hq hL hS hK hK' he he' (P1 := 4 * k) (P2 := 4 * l) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨x, x0, x1, x2⟩ := h.pc_ge q k
  obtain ⟨y, y0, y1, y2⟩ := h.mir.pc_ge q l
  have p1 := pairs_num hq ha x0 x2 (h.tq_small (by omega) hL hS) (h.near_le (by omega)).2.1 x1
  have p2 := pairs_num hq ha y0 y2 (h.mir.tq_small (by omega) hL hS') (h.mir.near_le (by omega)).2.1 y1
  have p3 := h.sxa_ge
  have v0 := vq_nonneg μ τ β
  have b0 := bm_nonneg β
  obtain ⟨u, u0, u1, u2, _, u3⟩ := h.le_small k0 hq hL hS
  obtain ⟨u', u0', u1', u2', _, u3'⟩ := h.mir.le_small l0 hq hL hS'
  have e7 : ∀ k x : Int, 4 * k * x = 4 * (k * x) := fun k x => Int.mul_assoc _ _ _
  rw [e7, e7] at st
  -- the third group
  have p4 : (q - 6) * (a * a) ≤ q * ((a - 2) * (a - 3)) := by
    have a2 := Int.mul_le_mul_of_nonneg_right ha (by omega : 0 ≤ (a : Int))
    have e1 : (q - 6) * ((a : Int) * a) = q * (a * a) - 6 * (a * a) := by grind
    have e2 : q * (((a : Int) - 2) * (a - 3)) = q * (a * a) - 5 * (q * a) + 6 * q := by grind
    have aa := mul_self_nonneg (a : Int)
    rw [Int.mul_assoc] at a2
    omega
  refine ⟨2 * (vq μ τ β * PC D sb sa p k) + 2 * (vq μ τ β * PC (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s l) + SXA D sb sa b c, u + u', ?_, ?_, by omega, by omega, fun g g' => by rw [u2 g, u2' g']; rfl, by omega⟩
  · have n1 : 0 ≤ PC D sb sa p k := su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (cb_nonneg _)
    have n2 : 0 ≤ PC (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s l := su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (cb_nonneg _)
    have := Int.mul_nonneg v0 n1
    have := Int.mul_nonneg v0 n2
    have := SXA_nonneg (D := D) (sb := sb) (sa := sa) b c
    omega
  · have r1 := Int.mul_le_mul_of_nonneg_left p1 v0
    have r2 := Int.mul_le_mul_of_nonneg_left p2 v0
    have r3 := Int.mul_le_mul_of_nonneg_left p4 b0
    have r4 := Int.mul_le_mul_of_nonneg_left p3 (by omega : 0 ≤ q)
    have e1 : (2 * vq μ τ β + bm β) * ((q - 6) * ((a : Int) * a)) = vq μ τ β * ((q - 6) * (a * a)) + vq μ τ β * ((q - 6) * (a * a)) + bm β * ((q - 6) * (a * a)) := by grind
    have e2 : q * (2 * (vq μ τ β * PC D sb sa p k) + 2 * (vq μ τ β * PC (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s l) + SXA D sb sa b c) =
        vq μ τ β * (q * (2 * PC D sb sa p k)) + vq μ τ β * (q * (2 * PC (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s l)) + q * SXA D sb sa b c := by grind
    have e3 : bm β * (q * (((a : Int) - 2) * (a - 3))) = q * (bm β * ((a - 2) * (a - 3))) := by grind
    rw [e1, e2]
    exact Int.add_le_add (Int.add_le_add r1 r2) (Int.le_trans r3 (by rw [e3]; exact r4))
/-- **The exact number** for bounded sizes: each pair of vertices of `A_{c+1}` and of `A_{c+2}` costs `vq μ τ β / 2`. -/
theorem Cor.master_sharp (h : Cor R L a b D sb sa c μ τ β p s) {k l q : Int} (hk : k = ct (OS D sb sa p)) (hl : l = ct (OS (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s))
    (kb : 100 * (k * k) ≤ 67 * b) (lb : 100 * (l * l) ≤ 67 * b) (hq : 100 ≤ q) (hL : 2 * q ≤ L) (hS : 5 * (q * SP D sb sa a b c) < a * b) (hV : 1000 * (vq μ τ β * a) ≤ b)
    {K K' e e' : Nat} (hK : (K : Int) = k) (hK' : (K' : Int) = l) (he : (e : Int) = pos (β - τ)) (he' : (e' : Int) = pos (β - μ)) (h1 : τ = β → 10 * k ≤ 9 * a) (h2 : μ = β → 10 * l ≤ 9 * a) :
    tri a (3 * a - m) * tri b (3 * b - n) + 4 * ((a - 1) * (k * k + l * l)) - 4 * ((k + l) * b) - 4 * ((a - 1) * (k * pos (β - τ) + l * pos (β - μ))) + 4 * ((k + l) * β) + 4 * (k * l) + 2 * (vq μ τ β * (a * (a - 1))) ≤
      4 * crossings D + (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) + 4 * (max (kappa e K) (kappa e' K') : Nat) := by
  obtain ⟨k0, l0, kl⟩ := h.kl
  rw [← hk] at k0 kl
  rw [← hl] at l0 kl
  have z := h.drw.reg.sizes
  have r2 := h.drw.reg.few
  have v0 := vq_nonneg μ τ β
  have va := Int.mul_nonneg v0 (by omega : 0 ≤ (a : Int) - 1)
  have va' : vq μ τ β * ((a : Int) - 1) = vq μ τ β * a - vq μ τ β := by rw [Int.mul_sub, Int.mul_one]
  have hS' : 5 * (q * SP (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) a b (2 - c)) < a * b := by rw [h.mir_SP]; exact hS
  have st := h.raw hk hl kb lb hq hL hS hK hK' he he' (P1 := 4 * (vq μ τ β * (a - 1)) + 4 * k) (P2 := 4 * (vq μ τ β * (a - 1)) + 4 * l) (by omega) (by omega) (by omega) (by omega)
  have q1 := h.pc_all (k := k) fun t it r => by
    have g := h.uc_far hq hL hS k0 kb it r
    have rn := rg_nonneg (R := LA D sa) t
    rcases (by omega : rg (LA D sa) t = 0 ∨ 1 ≤ rg (LA D sa) t) with e | e
    · rw [e, Int.mul_zero] at g; omega
    · exact e
  have q2 := h.mir.pc_all (k := l) fun t it r => by
    have g := h.mir.uc_far hq hL hS' l0 lb it r
    have rn := rg_nonneg (R := LA (Stable.mir D) fun s => 6 - sa s) t
    rcases (by omega : rg (LA (Stable.mir D) fun s => 6 - sa s) t = 0 ∨ 1 ≤ rg (LA (Stable.mir D) fun s => 6 - sa s) t) with e | e
    · rw [e, Int.mul_zero] at g; omega
    · exact e
  obtain ⟨u, u0, u1, u2, w2, u3⟩ := h.le_small k0 hq hL hS
  obtain ⟨u', u0', u1', u2', w2', u3'⟩ := h.mir.le_small l0 hq hL hS'
  have uz : u = 0 := by
    by_cases g : τ = β
    · exact u2 (h1 g)
    · exact w2 g
  have uz' : u' = 0 := by
    by_cases g : μ = β
    · exact u2' (h2 g)
    · exact w2' g
  subst uz uz'
  have q1' := Int.mul_le_mul_of_nonneg_left q1 v0
  have q2' := Int.mul_le_mul_of_nonneg_left q2 v0
  have e1 : ∀ k x : Int, (4 * (vq μ τ β * (a - 1)) + 4 * k) * x = 4 * (vq μ τ β * ((a - 1) * x)) + 4 * (k * x) := fun k x => by grind
  have e2 : ∀ x y : Int, vq μ τ β * (2 * x + 4 * y) = 2 * (vq μ τ β * x) + 4 * (vq μ τ β * y) := fun x y => by grind
  have n0 := SXA_nonneg (D := D) (sb := sb) (sa := sa) b c
  rw [e1, e1] at st
  rw [e2] at q1' q2'
  omega
end
end BookCrossing.Stable
