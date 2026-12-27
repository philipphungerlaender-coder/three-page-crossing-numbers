import BookCrossing.Square.Corners
/-!
# The sizes of the groups of the second part

`Cor3.master` is the number of crossings for the sizes `b - μ`, `b - τ`, `b - β`. The cost of the pairs of vertices of `A` is `2 vq + bm`, in units of `a ^ 2 / 4`. For the best sizes `Cor3.master_sharp` is the exact number.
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
/-- what is left of the words of `B_{c+1}`, from the mirror image -/
theorem Cor3.mir_XT2 (h : Cor3 R L a b D sb sa c μ τ β p s) : XT (Stable.mir (Stable.mir D)) (fun v => 6 - (6 - sb v)) (fun s => 6 - (6 - sa s)) a (2 - (2 - c)) p = XT D sb sa a c p := by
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
/-- the number of crossings in terms of the two corners, without pairs in the wrong order -/
theorem Cor3.star (h : Cor3 R L a b D sb sa c μ τ β p s) {k l : Int} (hk : k = ct (OS D sb sa p)) (hl : l = ct (OS (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s)) :
    tri a (3 * a - m) * tri b (3 * b - n) + 4 * (k * (V0 a b β + τ * (a - 1))) + 4 * ((a - 1) * (k * k - k)) + 4 * (l * (V0 a b β + μ * (a - 1))) + 4 * ((a - 1) * (l * l - l)) + 4 * (k * l) + SP D sb sa a b c
        + (XT D sb sa a c p + XT (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) a (2 - c) s) + (XY D sb sa c + XY (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c)) ≤
      4 * crossings D + 4 * (k * NL D sb sa p) + 4 * (l * NL (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s) + (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) := by
  have k := h.toCor.star hk hl
  have z := swaps_none h.hI
  omega
/-- **All terms together.** The last terms on the left side are not used for the special edges and the cells. -/
theorem Cor3.raw_all (h : Cor3 R L a b D sb sa c μ τ β p s) {k l : Int} (hk : k = ct (OS D sb sa p)) (hl : l = ct (OS (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s))
    (kb : 100 * (k * k) ≤ 92 * b) (lb : 100 * (l * l) ≤ 92 * b) {K K' e e' : Nat} (hK : (K : Int) = k) (hK' : (K' : Int) = l) (he : (e : Int) = pos (β - τ)) (he' : (e' : Int) = pos (β - μ)) :
    tri a (3 * a - m) * tri b (3 * b - n) + 4 * ((a - 1) * (k * k + l * l)) - 4 * ((k + l) * b) - 4 * ((a - 1) * (k * pos (β - τ) + l * pos (β - μ))) + 4 * ((k + l) * β) + 4 * (k * l)
        + (2 * (vq μ τ β * PC D sb sa p k) + 2 * (vq μ τ β * PC (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s l) + SXA D sb sa b c)
        + (4 * SQL D sb sa (pl c 2) + 4 * SQR D sb sa (pl c 1)) + (4 * SQL D sb sa c + 4 * SQR D sb sa c)
        + (XT D sb sa a c p + XT (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) a (2 - c) s) + (XY D sb sa c + XY (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c)) ≤
      4 * crossings D + (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) + 4 * (max (bonus e K) (bonus e' K') : Nat)
        + 2 * (b * UC D sb sa c k) + 2 * (b * UC (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) l)
        + 4 * (bi (decide (τ = β)) * LE D sb sa p k) + 4 * (bi (decide (μ = β)) * LE (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s l) := by
  obtain ⟨k0, l0, _⟩ := h.kl
  rw [← hk] at k0
  rw [← hl] at l0
  have st := h.star hk hl
  have tw := h.two_corners k0 l0 kb lb hK hK' he he'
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
/-- Every vertex of `A_{c+2}` with a wrong edge to `B_c`, except for the last one, costs `P1` more, and in the same way for the other corner. -/
theorem Cor3.raw (h : Cor3 R L a b D sb sa c μ τ β p s) {k l q P1 P2 : Int} (hk : k = ct (OS D sb sa p)) (hl : l = ct (OS (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s))
    (kb : 100 * (k * k) ≤ 92 * b) (lb : 100 * (l * l) ≤ 92 * b) (hq : 100 ≤ q) (hL : 2 * q ≤ L) (hS : 5 * (q * SP D sb sa a b c) < a * b)
    {K K' e e' : Nat} (hK : (K : Int) = k) (hK' : (K' : Int) = l) (he : (e : Int) = pos (β - τ)) (he' : (e' : Int) = pos (β - μ)) (p1 : 0 ≤ P1) (p1' : 100 * P1 ≤ 60 * b) (p2 : 0 ≤ P2) (p2' : 100 * P2 ≤ 60 * b) :
    tri a (3 * a - m) * tri b (3 * b - n) + 4 * ((a - 1) * (k * k + l * l)) - 4 * ((k + l) * b) - 4 * ((a - 1) * (k * pos (β - τ) + l * pos (β - μ))) + 4 * ((k + l) * β) + 4 * (k * l)
        + (2 * (vq μ τ β * PC D sb sa p k) + 2 * (vq μ τ β * PC (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s l) + SXA D sb sa b c)
        + (P1 * DN D sb sa c + P2 * DN (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c)) ≤
      4 * crossings D + (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) + 4 * (max (bonus e K) (bonus e' K') : Nat)
        + 4 * (bi (decide (τ = β)) * LE D sb sa p k) + 4 * (bi (decide (μ = β)) * LE (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s l) := by
  have hN := h.near
  have hc := h.hc
  have ix := mir_index hc
  obtain ⟨k0, l0, _⟩ := h.kl
  rw [← hk] at k0
  rw [← hl] at l0
  have st := h.raw_all hk hl kb lb hK hK' he he'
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
  have n1 := SQL_nonneg (D := D) (sb := sb) (sa := sa) c
  have n2 := SQR_nonneg (D := D) (sb := sb) (sa := sa) c
  have n3 := XY_nonneg (D := D) (sb := sb) (sa := sa) (c := c)
  have n4 := XY_nonneg (D := Stable.mir D) (sb := fun v => 6 - sb v) (sa := fun s => 6 - sa s) (c := 2 - c)
  omega
/-- only few vertices of `A_{c+2}` have a wrong edge to `B_c` -/
theorem Cor3.dn_small (h : Cor3 R L a b D sb sa c μ τ β p s) {q : Int} (hq : 100 ≤ q) (hL : 2 * q ≤ L) (hS : 5 * (q * SP D sb sa a b c) < a * b) : 100 * DN D sb sa c ≤ 5 * a := by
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
theorem Cor3.le_small (h : Cor3 R L a b D sb sa c μ τ β p s) {k q : Int} (hk : 0 ≤ k) (hq : 100 ≤ q) (hL : 2 * q ≤ L) (hS : 5 * (q * SP D sb sa a b c) < a * b) : ∃ y : Int, 0 ≤ y ∧ y ≤ k ∧ (10 * k ≤ 9 * a → y = 0) ∧ (τ ≠ β → y = 0) ∧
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
theorem Cor3.master (h : Cor3 R L a b D sb sa c μ τ β p s) {k l q : Int} (hk : k = ct (OS D sb sa p)) (hl : l = ct (OS (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s))
    (kb : 100 * (k * k) ≤ 92 * b) (lb : 100 * (l * l) ≤ 92 * b) (hq : 100 ≤ q) (ha : 100 * q ≤ a) (hL : 2 * q ≤ L) (hS : 5 * (q * SP D sb sa a b c) < a * b)
    {K K' e e' : Nat} (hK : (K : Int) = k) (hK' : (K' : Int) = l) (he : (e : Int) = pos (β - τ)) (he' : (e' : Int) = pos (β - μ)) :
    ∃ P E : Int, 0 ≤ P ∧ (2 * vq μ τ β + bm β) * ((q - 6) * (a * a)) ≤ q * P ∧ 0 ≤ E ∧ E ≤ k + l ∧ (10 * k ≤ 9 * a → 10 * l ≤ 9 * a → E = 0) ∧
      tri a (3 * a - m) * tri b (3 * b - n) + 4 * ((a - 1) * (k * k + l * l)) - 4 * ((k + l) * b) - 4 * ((a - 1) * (k * pos (β - τ) + l * pos (β - μ))) + 4 * ((k + l) * β) + 4 * (k * l) + P ≤
        4 * crossings D + (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) + 4 * (max (bonus e K) (bonus e' K') : Nat) + 4 * E := by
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
  have p3 : bm β * ((a - 2) * (a - 3)) ≤ SXA D sb sa b c := h.sxa_ge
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
theorem Cor3.master_sharp (h : Cor3 R L a b D sb sa c μ τ β p s) {k l q : Int} (hk : k = ct (OS D sb sa p)) (hl : l = ct (OS (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s))
    (kb : 100 * (k * k) ≤ 92 * b) (lb : 100 * (l * l) ≤ 92 * b) (hq : 100 ≤ q) (hL : 2 * q ≤ L) (hS : 5 * (q * SP D sb sa a b c) < a * b) (hV : 1000 * (vq μ τ β * a) ≤ b)
    {K K' e e' : Nat} (hK : (K : Int) = k) (hK' : (K' : Int) = l) (he : (e : Int) = pos (β - τ)) (he' : (e' : Int) = pos (β - μ)) (h1 : τ = β → 10 * k ≤ 9 * a) (h2 : μ = β → 10 * l ≤ 9 * a) :
    tri a (3 * a - m) * tri b (3 * b - n) + 4 * ((a - 1) * (k * k + l * l)) - 4 * ((k + l) * b) - 4 * ((a - 1) * (k * pos (β - τ) + l * pos (β - μ))) + 4 * ((k + l) * β) + 4 * (k * l) + 2 * (vq μ τ β * (a * (a - 1))) ≤
      4 * crossings D + (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) + 4 * (max (bonus e K) (bonus e' K') : Nat) := by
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
