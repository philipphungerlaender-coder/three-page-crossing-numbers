import BookCrossing.Square.Column
/-!
# The sizes of the groups in the formula with `i = 3`

For these sizes (`Third`), the pairs of vertices of `A_c` cost something, too: about `a ^ 2 / 3`, `5 a ^ 2 / 11` and `a ^ 2 / 4` crossings for `n ≡ 0, 2, 1 (mod 3)` (`Cor3.third_tt`).
`Cor3.third` is the number of crossings for these sizes. If one of the vertices of `A_{c+1}` or `A_{c+2}` next to a corner has too many wrong edges, this costs even more.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

/-- the sizes in the formula with `i = 3` -/
def Third (d : Nat) (μ τ β : Int) : Prop :=
  (d = 0 ∧ β = 3 ∧ ((μ = -1 ∧ τ = -2) ∨ (μ = -2 ∧ τ = -1))) ∨ (d = 1 ∧ β = 4 ∧ ((μ = -1 ∧ τ = -2) ∨ (μ = -2 ∧ τ = -1))) ∨ (d = 2 ∧ β = 4 ∧ μ = -1 ∧ τ = -1)
instance (d : Nat) (μ τ β : Int) : Decidable (Third d μ τ β) := by unfold Third; infer_instance
/-- the least cost of the pairs of vertices of `A_c`, in units of one quarter -/
def Need (d : Nat) (a X : Int) : Prop := (d = 0 → 4 * (a * a) - 52 * a ≤ 3 * X) ∧ (d = 1 → 20 * (a * a) - 212 * a ≤ 11 * X) ∧ (d = 2 → a * a - 14 * a ≤ X)

/-! ## The words -/
/-- the word of two vertices of `A_c` for `n ≡ 0 (mod 3)`; `r`, `r'` are the wrong edges of the first vertex to the right, and `l`, `l'` the ones of the second vertex to the left -/
theorem word0 {r r' l l' : Int} (h1 : 0 ≤ r) (h2 : 0 ≤ r') (h3 : 0 ≤ l) (h4 : 0 ≤ l') :
    4 * (1 - bi (decide (2 ≤ r) && !decide (2 ≤ l)) - bi ((decide (2 ≤ r + r') && !decide (2 ≤ r)) && decide (2 ≤ l))) ≤ wt3 (-(-1) - (l' + l) + r') (-(-2) - (r + r') + l') (-3 + r + l) := by
  have n0 := mul_succ_nonneg (-(-1) - (l' + l) + r')
  have n1 := mul_succ_nonneg (-(-2) - (r + r') + l')
  have n2 := mul_succ_nonneg (-3 + r + l)
  have w : 0 ≤ wt3 (-(-1) - (l' + l) + r') (-(-2) - (r + r') + l') (-3 + r + l) := by unfold wt3; omega
  have z : wt3 (-(-1) - (l' + l) + r') (-(-2) - (r + r') + l') (-3 + r + l) < 4 → r + l = 3 ∧ r + r' = 2 + l' := fun f => by have := wt3_zero f; omega
  by_cases g1 : 2 ≤ r <;> by_cases g2 : 2 ≤ l <;> by_cases g3 : 2 ≤ r + r' <;> simp only [g1, g2, g3, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, bi_true (p := true) rfl, bi_false (p := false) rfl] <;> omega
/-- the same for `n ≡ 1 (mod 3)` -/
theorem word2 {r r' l l' : Int} : 4 * (1 - bi (decide (2 ≤ r) || decide (2 ≤ l))) ≤ wt3 (-(-1) - (l' + l) + r') (-(-1) - (r + r') + l') (-4 + r + l) := by
  have n0 := mul_succ_nonneg (-(-1) - (l' + l) + r')
  have n1 := mul_succ_nonneg (-(-1) - (r + r') + l')
  have n2 := mul_succ_nonneg (-4 + r + l)
  have w : 0 ≤ wt3 (-(-1) - (l' + l) + r') (-(-1) - (r + r') + l') (-4 + r + l) := by unfold wt3; omega
  have z : wt3 (-(-1) - (l' + l) + r') (-(-1) - (r + r') + l') (-4 + r + l) < 4 → 3 ≤ r + l := fun f => by have := wt3_zero f; omega
  by_cases g1 : 2 ≤ r <;> by_cases g2 : 2 ≤ l <;> simp only [g1, g2, decide_true, decide_false, Bool.or_true, Bool.or_false, bi_true (p := true) rfl, bi_false (p := false) rfl] <;> omega
/-- the same for `n ≡ 2 (mod 3)` -/
theorem word1 {r r' l l' : Int} (h4 : 0 ≤ l') :
    4 * (2 - 2 * bi (decide (2 ≤ r)) - bi (!decide (2 ≤ r) && decide (2 ≤ l)) - bi ((decide (2 ≤ r + r') && !decide (2 ≤ r)) && decide (2 ≤ l))) ≤ wt3 (-(-1) - (l' + l) + r') (-(-2) - (r + r') + l') (-4 + r + l) := by
  have n0 := mul_succ_nonneg (-(-1) - (l' + l) + r')
  have n1 := mul_succ_nonneg (-(-2) - (r + r') + l')
  have n2 := mul_succ_nonneg (-4 + r + l)
  have w : 0 ≤ wt3 (-(-1) - (l' + l) + r') (-(-2) - (r + r') + l') (-4 + r + l) := by unfold wt3; omega
  have z : wt3 (-(-1) - (l' + l) + r') (-(-2) - (r + r') + l') (-4 + r + l) < 4 → 2 + l' ≤ r + r' := fun f => by have := wt3_zero f; omega
  have z2 : r ≤ 1 → l ≤ 1 → 8 ≤ wt3 (-(-1) - (l' + l) + r') (-(-2) - (r + r') + l') (-4 + r + l) := fun f1 f2 => by
    have m2 := Int.mul_le_mul (by omega : 1 ≤ -(-4 + r + l + 1)) (by omega : 2 ≤ -(-4 + r + l)) (by decide) (by omega)
    have e : -(-4 + r + l + 1) * -(-4 + r + l) = (-4 + r + l) * (-4 + r + l + 1) := by grind
    rw [e] at m2
    rcases (by omega : 1 ≤ -(-1) - (l' + l) + r' ∨ 1 ≤ -(-2) - (r + r') + l') with f | f
    · have := Int.mul_le_mul f (by omega : 2 ≤ -(-1) - (l' + l) + r' + 1) (by decide) (by omega)
      unfold wt3; omega
    · have := Int.mul_le_mul f (by omega : 2 ≤ -(-2) - (r + r') + l' + 1) (by decide) (by omega)
      unfold wt3; omega
  by_cases g1 : 2 ≤ r <;> by_cases g2 : 2 ≤ l <;> by_cases g3 : 2 ≤ r + r' <;> simp only [g1, g2, g3, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, bi_true (p := true) rfl, bi_false (p := false) rfl] <;> omega

section
variable {m n L a b : Nat} {R : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat} {c : Nat} {μ τ β : Int} {p s : Fin m}
/-- the words of the vertices of `A_c` -/
theorem Cor.XAc (h : Cor R L a b D sb sa c μ τ β p s) {x z : Fin m} (r : LA D sa x z = true) (jx : ga sa x = c) : XA D sb sa b x z =
    wt3 (-μ - (sig' (gb sb) (ga sa) (off D sb sa) z + sig (gb sb) (ga sa) (off D sb sa) z) + mu' (gb sb) (ga sa) (off D sb sa) x)
      (-τ - (mu (gb sb) (ga sa) (off D sb sa) x + mu' (gb sb) (ga sa) (off D sb sa) x) + sig' (gb sb) (ga sa) (off D sb sa) z)
      (-β + mu (gb sb) (ga sa) (off D sb sa) x + sig (gb sb) (ga sa) (off D sb sa) z) := by
  rw [h.near.XA_eq r, jx, h.u0, h.u1, h.u2]
/-- `Cor3.col_sum` for the mirror image: pairs of vertices of `A_c` with two wrong edges with `f = 2` to the left neighbour -/
theorem Cor3.col_mir (h : Cor3 R L a b D sb sa c μ τ β p s) {y : Fin n} (gy : gd (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) y = true) (ly : rg (LB D sb) y = 0) :
    4 * (su fun x => su fun z => bi (LA D sa x z) * (bi (Nat.beq (ga sa x) c) * (2 * bi (ty0 D sb sa x && ty0 D sb sa z)))) ≤ XY (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) + 4 * SQR D sb sa c := by
  have hN := h.near
  have hc := h.hc
  have oa := ord_a (D := D) hN.ra
  have k := h.mir.col_sum gy (by rw [mir_lf_b hN]; exact ly)
  rw [mir_SQL hN (by omega), show 2 - (2 - c) = c by omega] at k
  refine Int.le_trans (Int.mul_le_mul_of_nonneg_left ?_ (by decide)) k
  rw [su_comm fun x z => bi (LA D sa x z) * (bi (Nat.beq (ga sa x) c) * (2 * bi (ty0 D sb sa x && ty0 D sb sa z)))]
  refine su_le fun z => su_le fun x => ?_
  rw [mir_LA hN]
  refine bi_mul_le fun r => ?_
  have g := oa.grp x z r
  have e1 : Nat.beq (ga (fun s => 6 - sa s) z) (2 - c) = Nat.beq (ga sa x) c := bool_congr (by
    rw [mir_ga hN, ← g]
    have := hN.ga_lt x
    rw [beq_iff, beq_iff]; omega)
  have e2 : ∀ x, ty1 (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) x = ty0 D sb sa x := fun x => by unfold ty1 ty0; rw [(mir_a hN x).2.2.2.1]
  have e3 : ∀ x, ty0 D sb sa x = true → tw1 (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) x = true := fun x f => by
    unfold tw1
    rw [(mir_a hN x).2.2.2.2.2]
    have f := of_decide_eq_true f
    have e4 := yl_eq (off_lt D sb sa) (J := gb sb) (I := ga sa) x
    have e5 := edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) x
    exact decide_eq_true (by omega)
  rw [e1, e2, e2]
  refine bi_mul_le fun _ => ?_
  cases f1 : ty0 D sb sa x
  · have := bi_nonneg (ty0 D sb sa z && false)
    have := bi_nonneg (tw1 (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) z && tw1 (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) x)
    rw [Bool.false_and, bi_false (p := false) rfl]; omega
  · cases f2 : ty0 D sb sa z
    · have := bi_nonneg (tw1 (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) z && tw1 (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) x)
      rw [Bool.and_false, Bool.false_and, bi_false (p := false) rfl]; omega
    · rw [e3 x f1, e3 z f2]; decide

/-- the terms that belong to the pairs of vertices of `A_c` -/
def TT (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (b c : Nat) : Int :=
  SXA D sb sa b c + (4 * SQL D sb sa c + 4 * SQR D sb sa c) + (XY D sb sa c + XY (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c))
/-- **The pairs of vertices of `A_c`** for the sizes `Third`, where the larger one of the two groups is `B_{c+1}` -/
theorem Cor3.third_one (h : Cor3 R L a b D sb sa c μ τ β p s) {d : Nat} (t : Third d μ τ β) (le : τ ≤ μ) {y y' : Fin n} (gy : gd D sb sa c y = true) (ly : lf (LB D sb) y = 0)
    (gy' : gd (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) y' = true) (ly' : rg (LB D sb) y' = 0) : Need d a (TT D sb sa b c) := by
  have oa := ord_a (D := D) h.near.ra
  have z := h.drw.reg.sizes
  have k1 := h.col_sum gy ly
  have k2 := h.col_mir gy' ly'
  have sz := h.sizes.1
  have tw : ∀ x, ty1 D sb sa x = true → tw1 D sb sa x = true := fun x f => by
    unfold tw1
    have f := of_decide_eq_true f
    have e4 := yr_eq (off_lt D sb sa) (J := gb sb) (I := ga sa) x
    have e5 := edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) x
    exact decide_eq_true (by omega)
  -- all terms of a pair
  have all : ∀ W : Fin m → Fin m → Int, (∀ x z, LA D sa x z = true → ga sa x = c → 4 * W x z ≤ XA D sb sa b x z) →
      4 * (su fun x => su fun z => bi (LA D sa x z) * (bi (Nat.beq (ga sa x) c) * (W x z + (bi (ty1 D sb sa x && ty1 D sb sa z) + bi (tw1 D sb sa x && tw1 D sb sa z)) + 2 * bi (ty0 D sb sa x && ty0 D sb sa z)))) ≤ TT D sb sa b c := fun W hW => by
    have k3 : 4 * (su fun x => su fun z => bi (LA D sa x z) * (bi (Nat.beq (ga sa x) c) * W x z)) ≤ SXA D sb sa b c := by
      unfold SXA
      rw [← su_smul]
      refine su_le fun x => ?_
      rw [← su_smul]
      refine su_le fun z => ?_
      rw [Int.mul_left_comm]
      refine bi_mul_le fun r => ?_
      rw [Int.mul_left_comm]
      exact bi_mul_le fun e => hW x z r (beq_iff.1 e)
    have e : (su fun x => su fun z => bi (LA D sa x z) * (bi (Nat.beq (ga sa x) c) * (W x z + (bi (ty1 D sb sa x && ty1 D sb sa z) + bi (tw1 D sb sa x && tw1 D sb sa z)) + 2 * bi (ty0 D sb sa x && ty0 D sb sa z)))) =
        (su fun x => su fun z => bi (LA D sa x z) * (bi (Nat.beq (ga sa x) c) * W x z)) + (su fun x => su fun z => bi (LA D sa x z) * (bi (Nat.beq (ga sa x) c) * (bi (ty1 D sb sa x && ty1 D sb sa z) + bi (tw1 D sb sa x && tw1 D sb sa z))))
          + su fun x => su fun z => bi (LA D sa x z) * (bi (Nat.beq (ga sa x) c) * (2 * bi (ty0 D sb sa x && ty0 D sb sa z))) := by
      rw [← su_add, ← su_add]
      refine su_congr fun x => ?_
      rw [← su_add, ← su_add]
      exact su_congr fun z => by grind
    rw [e]
    unfold TT; omega
  have ye : ∀ x, yr (gb sb) (ga sa) (off D sb sa) x = mu (gb sb) (ga sa) (off D sb sa) x + mu' (gb sb) (ga sa) (off D sb sa) x := yr_eq (off_lt D sb sa) (J := gb sb) (I := ga sa)
  have N1 : gs (ga sa) c * gs (ga sa) c = a * a - 4 * a + 4 := by rw [sz]; grind
  unfold Need
  rcases t with ⟨rfl, rfl, t⟩ | ⟨rfl, rfl, t⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ : μ = -1 ∧ τ = -2 := by omega
    have k := oa.sum0 (ty1 D sb sa) (tw1 D sb sa) (ty0 D sb sa) c tw
    have q := all (fun x z => 1 - bi (ty1 D sb sa x && !ty0 D sb sa z) - bi ((tw1 D sb sa x && !ty1 D sb sa x) && ty0 D sb sa z)) fun x z r jx => by
      have ex := edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) x
      have ez := edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) z
      rw [h.XAc r jx]
      unfold ty1 tw1 ty0
      rw [ye]
      exact word0 ex.1 ex.2.1 ez.2.2.1 ez.2.2.2
    have q : 4 * (su fun x => su fun y => bi (LA D sa x y) * (bi (Nat.beq (ga sa x) c) * F0 (ty1 D sb sa x) (tw1 D sb sa x) (ty0 D sb sa x) (ty1 D sb sa y) (tw1 D sb sa y) (ty0 D sb sa y))) ≤ TT D sb sa b c := q
    refine ⟨fun _ => by omega, fun e => absurd e (by decide), fun e => absurd e (by decide)⟩
  · obtain ⟨rfl, rfl⟩ : μ = -1 ∧ τ = -2 := by omega
    have k := oa.sum1 (ty1 D sb sa) (tw1 D sb sa) (ty0 D sb sa) c tw
    have q := all (fun x z => 2 - 2 * bi (ty1 D sb sa x) - bi (!ty1 D sb sa x && ty0 D sb sa z) - bi ((tw1 D sb sa x && !ty1 D sb sa x) && ty0 D sb sa z)) fun x z r jx => by
      have ez := edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) z
      rw [h.XAc r jx]
      unfold ty1 tw1 ty0
      rw [ye]
      exact word1 ez.2.2.2
    have q : 4 * (su fun x => su fun y => bi (LA D sa x y) * (bi (Nat.beq (ga sa x) c) * F1 (ty1 D sb sa x) (tw1 D sb sa x) (ty0 D sb sa x) (ty1 D sb sa y) (tw1 D sb sa y) (ty0 D sb sa y))) ≤ TT D sb sa b c := q
    refine ⟨fun e => absurd e (by decide), fun _ => by omega, fun e => absurd e (by decide)⟩
  · have k := oa.sum2 (ty1 D sb sa) (ty0 D sb sa) c
    have q := all (fun x z => 1 - bi (ty1 D sb sa x || ty0 D sb sa z)) fun x z r jx => by
      rw [h.XAc r jx]
      exact word2
    have q' : (su fun x => su fun y => bi (LA D sa x y) * (bi (Nat.beq (ga sa x) c) * F2 (ty1 D sb sa x) (ty0 D sb sa x) (ty1 D sb sa y) (ty0 D sb sa y))) ≤
        su fun x => su fun z => bi (LA D sa x z) * (bi (Nat.beq (ga sa x) c) * (1 - bi (ty1 D sb sa x || ty0 D sb sa z) + (bi (ty1 D sb sa x && ty1 D sb sa z) + bi (tw1 D sb sa x && tw1 D sb sa z)) + 2 * bi (ty0 D sb sa x && ty0 D sb sa z))) :=
      su_le fun x => su_le fun z => bi_mul_le fun _ => bi_mul_le fun _ => by
        have a1 := tw x
        have a2 := tw z
        unfold F2
        revert a1 a2
        cases ty1 D sb sa x <;> cases tw1 D sb sa x <;> cases ty0 D sb sa x <;> cases ty1 D sb sa z <;> cases tw1 D sb sa z <;> cases ty0 D sb sa z <;> decide
    refine ⟨fun e => absurd e (by decide), fun e => absurd e (by decide), fun _ => by omega⟩

/-! ## The mirror image -/
theorem mir_gd2 (h : Close L a b D sb sa) (hc : c < 3) (v : Fin n) : gd (Stable.mir (Stable.mir D)) (fun v => 6 - (6 - sb v)) (fun s => 6 - (6 - sa s)) (2 - (2 - c)) v = gd D sb sa c v := bool_congr (by
  rw [gd_iff, gd_iff, mir_gb h.mir, mir_gb h, (mir_b h.mir v).1, (mir_b h.mir v).2.1, (mir_b h v).2.2.2.1, (mir_b h v).2.2.2.2.1, show 2 - (2 - c) = c by omega]
  have := gb_lt sb v
  rw [show (3 - (3 - gb sb v) % 3) % 3 = gb sb v by omega])
theorem mir_XY2 (h : Close L a b D sb sa) (hc : c < 3) : XY (Stable.mir (Stable.mir D)) (fun v => 6 - (6 - sb v)) (fun s => 6 - (6 - sa s)) (2 - (2 - c)) = XY D sb sa c := by
  unfold XY
  refine su_congr fun v => su_congr fun w => ?_
  rw [mir_LB h.mir, mir_LB h, mir_gd2 h hc]
  unfold qd
  rw [(mir_b h.mir w).2.2.2.1, (mir_b h.mir w).2.2.2.2.1, (mir_b h w).1, (mir_b h w).2.1]
theorem mir_TT (h : Close L a b D sb sa) (hc : c < 3) : TT (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) b (2 - c) = TT D sb sa b c := by
  have h2 : 2 - c < 3 := by omega
  unfold TT
  rw [mir_SXA h h2, mir_SQL h h2, mir_SQR h h2, mir_XY2 h hc, show 2 - (2 - c) = c by omega]
  omega

/-! ## The corners -/
/-- **The last vertex of `B_c`** has exactly one wrong edge to `A_{c+2}`, with `f = 1`, or the words of `B_c` cost at least `b / 6`. Here only the last vertex of `A_{c+2}` can have wrong edges to `B_c`. -/
theorem Cor3.corner_case (h : Cor3 R L a b D sb sa c μ τ β p s) (d0 : DN D sb sa c = 0) :
    2 * (b : Int) ≤ 3 * XT (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) a (2 - c) s ∨ ∃ y, gd (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) y = true ∧ rg (LB D sb) y = 0 := by
  have hN := h.near
  have hc := h.hc
  have oa := ord_a (D := D) hN.ra
  have ob := ord_b (D := D) hN.rb
  have pp := pl_12 hc
  have bz := h.drw.reg.sizes
  obtain ⟨H, H0, H1, _, _, H2⟩ := h.drw.dev_b
  have u := H2 _ hc
  rw [h.u0] at u
  have sz := h.sizes.2.2.2.1
  -- the last vertex
  obtain ⟨v, hv⟩ := su_exists (P := fun w => Nat.beq (gb sb w) c) (by show 1 ≤ gs (gb sb) c; omega)
  obtain ⟨x, x1, x2⟩ := ob.rev.exists_first v
  have jx : gb sb x = c := x1.trans (beq_iff.1 hv)
  have x2 : rg (LB D sb) x = 0 := x2
  have sx := ob.size x
  rw [jx, sz, x2] at sx
  -- the last vertex of `A_{c+2}`
  obtain ⟨z, z1, z2⟩ := oa.rev.exists_first p
  have z1 : ga sa z = pl c 2 := z1.trans h.hp
  have z2 : rg (LA D sa) z = 0 := z2
  have one : xl (gb sb) (ga sa) (off D sb sa) x ≤ 1 := by
    rw [← su_eq1 z]
    unfold xl
    refine su_le fun t => bi_le fun r => ?_
    have r := Bool.and_eq_true_iff.1 r
    have it := beq_iff.1 r.1
    rw [jx] at it
    rcases oa.tot z t (z1.trans it.symm) with g | g | g
    · exact decide_eq_true g
    · have := ex_su (P := fun u => LA D sa z u) g
      unfold rg at z2; omega
    · exfalso
      have g1 : 1 ≤ rg (LA D sa) t := ex_su (P := fun u => LA D sa t u) g
      have g2 : 1 ≤ yr (gb sb) (ga sa) (off D sb sa) t := ex_su (P := fun w => Nat.beq (gb sb w) (pl (ga sa t) 1) && !Nat.beq (off D sb sa w t) 0) (w := x) (by rw [it, pp.2.2.1, jx, Nat.beq_refl, r.2]; rfl)
      have g3 := ex_su (P := fun v => Nat.beq (ga sa v) (pl c 2) && (!cln D sb sa v && decide (1 ≤ rg (LA D sa) v))) (w := t) (by
        unfold cln; rw [it, Nat.beq_refl, decide_eq_true g1, decide_eq_false (by omega)]; rfl)
      unfold DN at d0; omega
  have ex := edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) x
  have xe := xl_eq (off_lt D sb sa) (J := gb sb) (I := ga sa) x
  by_cases g : lam (gb sb) (ga sa) (off D sb sa) x = 0 ∧ lam' (gb sb) (ga sa) (off D sb sa) x = 1
  · refine Or.inr ⟨x, gd_iff.2 ⟨?_, by rw [(mir_b hN x).1]; exact g.1, by rw [(mir_b hN x).2.1]; exact g.2⟩, x2⟩
    rw [mir_gb hN, jx]
    have e2 : pl (2 - c) 1 = (2 - c + 1) % 3 := rfl
    omega
  · left
    have gm := h.good_many jx (by omega)
    have k : 4 * (su fun w => bi (LB D sb w x && (!OR (gb sb) (ga sa) (off D sb sa) w s && decide (xr (gb sb) (ga sa) (off D sb sa) w = 0)))) ≤ XT (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) a (2 - c) s := by
      rw [mir_XT hN hc]
      refine Int.le_trans ?_ (su_ge (F := fun x => su fun w => bi (LB D sb w x) * (bi (Nat.beq (gb sb x) c && (!OR (gb sb) (ga sa) (off D sb sa) w s && decide (xr (gb sb) (ga sa) (off D sb sa) w = 0))) * XB D sb sa a w x))
        (fun _ => su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (Int.mul_nonneg (bi_nonneg _) (XB_nonneg _ _))) x)
      rw [← su_smul]
      refine su_le fun w => ?_
      rw [bi_and, Int.mul_left_comm, jx, Nat.beq_refl, Bool.true_and]
      refine bi_mul_le fun r => ?_
      rw [Int.mul_comm]
      refine bi_mul_le fun r' => ?_
      have ew := no_edges.1 (of_decide_eq_true (Bool.and_eq_true_iff.1 r').2)
      rw [h.XB0 r ((ob.grp w x r).trans jx), ew.1, ew.2]
      refine Int.not_lt.1 fun f => ?_
      have := wt3_zero f
      omega
    omega
/-- the vertices with a wrong edge to `B_c` for which only few vertices are before them -/
theorem Cor3.uc_zero (h : Cor3 R L a b D sb sa c μ τ β p s) {q k : Int} (hq : 100 ≤ q) (hL : 2 * q ≤ L) (hS : 5 * (q * SP D sb sa a b c) < a * b) (hk : 0 ≤ k) (kb : 100 * (k * k) ≤ 92 * b) (d0 : DN D sb sa c = 0) : UC D sb sa c k = 0 := su_zero fun t => bi_false (Bool.eq_false_iff.2 fun r => by
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff] at r
  have bz := h.drw.reg.sizes
  have g := h.uc_far hq hL hS hk kb r.1 r.2.2
  have rn := rg_nonneg (R := LA D sa) t
  have g1 : 1 ≤ rg (LA D sa) t := by
    rcases (by omega : rg (LA D sa) t = 0 ∨ 1 ≤ rg (LA D sa) t) with e | e
    · rw [e, Int.mul_zero] at g; omega
    · exact e
  have g3 := ex_su (P := fun v => Nat.beq (ga sa v) (pl c 2) && (!cln D sb sa v && decide (1 ≤ rg (LA D sa) v))) (w := t) (by rw [r.1, Nat.beq_refl, r.2.1, decide_eq_true g1]; rfl)
  unfold DN at d0; omega)
theorem Third.mir {d : Nat} (t : Third d μ τ β) : Third d τ μ β := by unfold Third at *; omega
/-- **The number of crossings for the sizes `Third`** -/
theorem Cor3.third (h : Cor3 R L a b D sb sa c μ τ β p s) {d : Nat} (t : Third d μ τ β) {k l q : Int} (hk : k = ct (OS D sb sa p)) (hl : l = ct (OS (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s))
    (kb : 100 * (k * k) ≤ 92 * b) (lb : 100 * (l * l) ≤ 92 * b) (hq : 100 ≤ q) (ha : 100 * q ≤ a) (hL : 2 * q ≤ L) (hS : 5 * (q * SP D sb sa a b c) < a * b)
    {K K' e e' : Nat} (hK : (K : Int) = k) (hK' : (K' : Int) = l) (he : (e : Int) = pos (β - τ)) (he' : (e' : Int) = pos (β - μ)) :
    ∃ P X : Int, 2 * vq μ τ β * ((q - 6) * (a * a)) ≤ q * P ∧ (3 * (b : Int) ≤ 5 * X + 5 ∨ Need d a X) ∧
      tri a (3 * a - m) * tri b (3 * b - n) + 4 * ((a - 1) * (k * k + l * l)) - 4 * ((k + l) * b) - 4 * ((a - 1) * (k * pos (β - τ) + l * pos (β - μ))) + 4 * ((k + l) * β) + 4 * (k * l) + (P + X) ≤
        4 * crossings D + (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) + 4 * (max (bonus e K) (bonus e' K') : Nat) := by
  have hN := h.near
  have hc := h.hc
  have z := h.drw.reg.sizes
  obtain ⟨k0, l0, _⟩ := h.kl
  rw [← hk] at k0
  rw [← hl] at l0
  have hS' : 5 * (q * SP (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) a b (2 - c)) < a * b := by rw [h.mir_SP]; exact hS
  have n0 := SXA_nonneg (D := D) (sb := sb) (sa := sa) b c
  have t1 : bi (decide (τ = β)) = 0 := bi_false (decide_eq_false (by unfold Third at t; omega))
  have t2 : bi (decide (μ = β)) = 0 := bi_false (decide_eq_false (by unfold Third at t; omega))
  have v0 := vq_nonneg μ τ β
  -- the pairs of vertices of the other two groups
  obtain ⟨P, hP⟩ : ∃ P, P = 2 * (vq μ τ β * PC D sb sa p k) + 2 * (vq μ τ β * PC (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s l) := ⟨_, rfl⟩
  have P1 : 2 * vq μ τ β * ((q - 6) * (a * a)) ≤ q * P := by
    obtain ⟨x, x0, x1, x2⟩ := h.pc_ge q k
    obtain ⟨y, y0, y1, y2⟩ := h.mir.pc_ge q l
    have p1 := pairs_num hq ha x0 x2 (h.tq_small (by omega) hL hS) (h.near_le (by omega)).2.1 x1
    have p2 := pairs_num hq ha y0 y2 (h.mir.tq_small (by omega) hL hS') (h.mir.near_le (by omega)).2.1 y1
    have r1 := Int.mul_le_mul_of_nonneg_left p1 v0
    have r2 := Int.mul_le_mul_of_nonneg_left p2 v0
    have e1 : 2 * vq μ τ β * ((q - 6) * ((a : Int) * a)) = vq μ τ β * ((q - 6) * (a * a)) + vq μ τ β * ((q - 6) * (a * a)) := by grind
    have e2 : q * P = vq μ τ β * (q * (2 * PC D sb sa p k)) + vq μ τ β * (q * (2 * PC (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s l)) := by rw [hP]; grind
    rw [e1, e2]
    exact Int.add_le_add r1 r2
  have d0 := DN_nonneg (D := D) (sb := sb) (sa := sa) (c := c)
  have d0' := DN_nonneg (D := Stable.mir D) (sb := fun v => 6 - sb v) (sa := fun s => 6 - sa s) (c := 2 - c)
  by_cases g : DN D sb sa c = 0 ∧ DN (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) = 0
  · have st := h.raw_all hk hl kb lb hK hK' he he'
    rw [h.uc_zero hq hL hS k0 kb g.1, h.mir.uc_zero hq hL hS' l0 lb g.2, t1, t2, ← hP] at st
    have n1 := SQL_nonneg (D := D) (sb := sb) (sa := sa) (pl c 2)
    have n2 := SQR_nonneg (D := D) (sb := sb) (sa := sa) (pl c 1)
    have n3 := SQL_nonneg (D := D) (sb := sb) (sa := sa) c
    have n4 := SQR_nonneg (D := D) (sb := sb) (sa := sa) c
    have n5 := XT_nonneg (D := D) (sb := sb) (sa := sa) (a := a) (c := c) (p := p)
    have n6 := XT_nonneg (D := Stable.mir D) (sb := fun v => 6 - sb v) (sa := fun s => 6 - sa s) (a := a) (c := 2 - c) (p := s)
    have n7 := XY_nonneg (D := D) (sb := sb) (sa := sa) (c := c)
    have n8 := XY_nonneg (D := Stable.mir D) (sb := fun v => 6 - sb v) (sa := fun s => 6 - sa s) (c := 2 - c)
    rcases h.corner_case g.1 with f | ⟨y', gy', ly'⟩
    · exact ⟨P, XT D sb sa a c p + XT (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) a (2 - c) s, P1, Or.inl (by omega), by omega⟩
    · rcases h.mir.corner_case g.2 with f | ⟨y, gy, ly⟩
      · rw [h.mir_XT2] at f
        exact ⟨P, XT D sb sa a c p + XT (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) a (2 - c) s, P1, Or.inl (by omega), by omega⟩
      · refine ⟨P, TT D sb sa b c, P1, Or.inr ?_, by unfold TT; omega⟩
        rcases Int.le_total τ μ with le | le
        · exact h.third_one t le (by rw [← mir_gd2 hN hc]; exact gy) (by rw [← mir_rg_b hN]; exact ly) gy' ly'
        · rw [← mir_TT hN hc]
          exact h.mir.third_one t.mir le gy' (by rw [mir_lf_b hN]; exact ly') gy ly
  · have Q1 := Int.mul_ediv_add_emod (3 * (b : Int)) 5
    have Q2 := Int.emod_nonneg (3 * (b : Int)) (by decide : (5 : Int) ≠ 0)
    have Q3 := Int.emod_lt_of_pos (3 * (b : Int)) (by decide : (0 : Int) < 5)
    generalize 3 * (b : Int) / 5 = Q at Q1
    have st := h.raw hk hl kb lb hq hL hS hK hK' he he' (P1 := Q) (P2 := Q) (by omega) (by omega) (by omega) (by omega)
    rw [t1, t2, ← hP] at st
    have m1 := Int.mul_nonneg (by omega : 0 ≤ Q) d0
    have m2 := Int.mul_nonneg (by omega : 0 ≤ Q) d0'
    have m3 : Q ≤ Q * DN D sb sa c + Q * DN (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c) := by
      rcases (by omega : 1 ≤ DN D sb sa c ∨ 1 ≤ DN (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) (2 - c)) with f | f
      · have := Int.mul_le_mul_of_nonneg_left f (by omega : 0 ≤ Q); omega
      · have := Int.mul_le_mul_of_nonneg_left f (by omega : 0 ≤ Q); omega
    exact ⟨P, Q, P1, Or.inl (by omega), by omega⟩
end
end BookCrossing.Stable
