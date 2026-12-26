import BookCrossing.Sharp.Coarse2
/-!
# The coarse structure of an optimal drawing if `n` is much larger than `m`

As `Coarse.lean` and `Coarse2.lean`, but `b` may be arbitrarily large compared with `a`. Here at most one vertex is missing in the first part, so `3 a ≤ m + 1`.
Then every wrong edge between opposite groups has at least the value `-5 a`, up to the loss because of groups of a wrong size.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem coarse_sum_w {A B C G H P Q R ay bx xy al bl lx ly l l' x y a b X Y : Int} (c : -(2 * P + 2 * xy + (y + 2) + 1) ≤ C) (t1 : Q - 2 * bx ≤ A) (t2 : R - 2 * ay ≤ B)
    (t3 : al - lx - 2 * l ≤ G) (t4 : bl - ly - 2 * l' ≤ H) (t5 : 100 * lx ≤ al) (t6 : 100 * ly ≤ bl) (t7 : 1000 * l ≤ al) (t8 : 1000 * l' ≤ bl) (hX : 100 * X ≤ al) (hY : 100 * Y ≤ bl)
    (u1 : 100 * xy ≤ bx) (u2 : 1000 * x ≤ bx) (u3 : 1000 * y ≤ ay) (u4 : P ≤ xy + 2 * x + 2 * y + 4) (w1 : -a ≤ R) (w2 : 0 ≤ Q) (q1 : 0 ≤ ay) (q2 : 0 ≤ bx) (al0 : 0 ≤ al) (bl0 : 0 ≤ bl)
    (ha : 1000 ≤ a) (_hb : 1000 ≤ b) :
    3 * al + 3 * bl - 5 * a - 20 * (ay + bx) ≤ 4 * A + 4 * B + 4 * C + 4 * G + 4 * H - 8 * X - 8 * Y := by
  have s1 : -(ay + bx + a) ≤ 10 * C := by
    clear t1 t2 t3 t4 t5 t6 t7 t8 hX hY w1 w2 al0 bl0 _hb
    omega
  have s2 : 9 * al ≤ 10 * G := by clear c t1 t2 t4 t6 t8 hY u1 u2 u3 u4 w1 w2; omega
  have s3 : 9 * bl ≤ 10 * H := by clear c t1 t2 t3 t5 t7 hX u1 u2 u3 u4 w1 w2; omega
  have s4 : -(2 * (ay + bx)) - a ≤ A + B := by clear c t3 t4 t5 t6 t7 t8 hX hY u1 u2 u3 u4; omega
  clear c t1 t2 t3 t4 t5 t6 t7 t8 u1 u2 u3 u4 w1 w2
  omega

/-- the value of an edge between opposite groups, up to terms of the size of a group of the first part -/
theorem coarse_value_w {a b l r l' r' h0 h1 h2 e0 e1 e2 X Y d d' x y : Int} (ha : 1000 ≤ a) (hb : 1000 ≤ b) (hl : 0 ≤ l) (hl' : 0 ≤ l')
    (s : l + r + 1 = b + h0) (s' : l' + r' + 1 = a + e1) (hX : 100 * X ≤ a * l) (hY : 100 * Y ≤ b * l')
    (e : e0 + e1 + e2 = -d) (h : h0 + h1 + h2 = -d') (hx : x = pos e0 + pos e1 + pos e2) (hy : y = pos h0 + pos h1 + pos h2) (hxa : 100 * x ≤ a) (hyb : 100 * y ≤ b)
    (hd : 0 ≤ d ∧ d ≤ 1) (hd' : 0 ≤ d' ∧ d' ≤ 2) :
    3 * (a * l) + 3 * (b * l') - 5 * a - 20 * (a * y + b * x) ≤ valn a b l r l' r' h0 h1 h2 e0 e1 e2 X Y := by
  rw [valn_eq s s']
  have e0' := pos_nonneg e0
  have e1' := pos_nonneg e1
  have e2' := pos_nonneg e2
  have h0' := pos_nonneg h0
  have h1' := pos_nonneg h1
  have h2' := pos_nonneg h2
  have e0'' := le_pos e0
  have e1'' := le_pos e1
  have e2'' := le_pos e2
  have h0'' := le_pos h0
  have h1'' := le_pos h1
  have h2'' := le_pos h2
  have hx0 : 0 ≤ x := by omega
  have hy0 : 0 ≤ y := by omega
  have E0 : -(x + 2) ≤ e0 := by omega
  have E1 : -(x + 2) ≤ e1 ∧ e1 ≤ x := by omega
  have E2' : -(x + 1) ≤ e2 := by omega
  have E2 : -(x + 2) ≤ e2 ∧ e2 ≤ x := by omega
  have H0 : -(y + 2) ≤ h0 ∧ h0 ≤ y := by omega
  have H1 : -(y + 2) ≤ h1 ∧ h1 ≤ y := by omega
  have H2 : -(y + 2) ≤ h2 := by omega
  have X1 : 0 ≤ pos e1 ∧ pos e1 ≤ x := by omega
  have Y0 : 0 ≤ pos h0 ∧ pos h0 ≤ y := by omega
  clear hx hy e h e0' e1' e2' h0' h1' h2' e0'' e2'' h1'' h2'' hd hd' s s'
  generalize pos e1 = x1 at *
  generalize pos h0 = y0 at *
  have c := class_const E1 E2 H0 H1 X1 Y0 h0'' (by omega) (by omega)
  have t1 : 0 - 2 * (b * x) ≤ b * (e2 + 1 - x1) := by
    have p1 := Int.mul_nonneg (by omega : 0 ≤ b) (by omega : 0 ≤ (e2 + 1 - x1) - (- 2 * x)); grind
  have t2 : a * (-1) - 2 * (a * y) ≤ a * (h1 + 1 - y0) := by
    have p1 := Int.mul_nonneg (by omega : 0 ≤ a) (by omega : 0 ≤ (h1 + 1 - y0) - (-1 - 2 * y)); grind
  have t3 : a * l - l * x - 2 * l ≤ l * (a + e0 + (x1 - e1)) := by
    have p1 := Int.mul_nonneg hl (by omega : 0 ≤ (a + e0 + (x1 - e1)) - (a - x - 2)); grind
  have t4 : b * l' - l' * y - 2 * l' ≤ l' * (b + h2 + (y0 - h0)) := by
    have p1 := Int.mul_nonneg hl' (by omega : 0 ≤ (b + h2 + (y0 - h0)) - (b - y - 2)); grind
  have t5 : 100 * (l * x) ≤ a * l := by
    have p1 := Int.mul_le_mul_of_nonneg_left hxa hl; grind
  have t6 : 100 * (l' * y) ≤ b * l' := by
    have p1 := Int.mul_le_mul_of_nonneg_left hyb hl'; grind
  have t7 : 1000 * l ≤ a * l := Int.mul_le_mul_of_nonneg_right ha hl
  have t8 : 1000 * l' ≤ b * l' := Int.mul_le_mul_of_nonneg_right hb hl'
  have u1 : 100 * (x * y) ≤ b * x := by
    have p1 := Int.mul_le_mul_of_nonneg_left hyb hx0; grind
  have u2 : 1000 * x ≤ b * x := Int.mul_le_mul_of_nonneg_right hb hx0
  have u3 : 1000 * y ≤ a * y := Int.mul_le_mul_of_nonneg_right ha hy0
  have u4 : (x + 2) * (y + 2) ≤ x * y + 2 * x + 2 * y + 4 := by grind
  have al : 0 ≤ a * l := Int.mul_nonneg (by omega) hl
  have bl : 0 ≤ b * l' := Int.mul_nonneg (by omega) hl'
  have q1 := Int.mul_nonneg (by omega : 0 ≤ a) hy0
  have q2 := Int.mul_nonneg (by omega : 0 ≤ b) hx0
  have hV : ∀ A B C E F G H : Int, 4 * (A + B + C - E - F + G + H - 2 * X - 2 * Y) = 4 * A + 4 * B + 4 * (C - E - F) + 4 * G + 4 * H - 8 * X - 8 * Y := by intros; omega
  rw [hV]
  exact coarse_sum_w c t1 t2 t3 t4 t5 t6 t7 t8 hX hY u1 u2 u3 u4 (by omega) (by omega) q1 q2 al bl ha hb

theorem coarse_class_w {a b l l' K V : Int} (ha : 1000 ≤ a) (hb : 1000 ≤ b) (hab : a ≤ b) (hl : 0 ≤ l) (hl' : 0 ≤ l')
    (hV : 3 * (a * l) + 3 * (b * l') - 5 * a - K ≤ V) : ((l ≤ 20 ∧ l' ≤ 20) ∧ 0 ≤ V + 5 * a + K) ∨ a * (l + 1) - K ≤ V ∨ b * (l' + 1) - K ≤ V := by
  have al : 0 ≤ a * l := Int.mul_nonneg (by omega) hl
  have bl : 0 ≤ b * l' := Int.mul_nonneg (by omega) hl'
  have a1 : a * (l + 1) = a * l + a := by grind
  have a2 : b * (l' + 1) = b * l' + b := by grind
  rw [a1, a2]
  rcases (by omega : l ≤ 20 ∨ 21 ≤ l) with g | g
  · rcases (by omega : l' ≤ 20 ∨ 21 ≤ l') with g' | g'
    · exact Or.inl ⟨⟨g, g'⟩, by omega⟩
    · right; right
      have := Int.mul_le_mul_of_nonneg_left g' (by omega : 0 ≤ b); omega
  · right; left
    have := Int.mul_le_mul_of_nonneg_left g (by omega : 0 ≤ a); omega

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
theorem NearAny.value_L_w (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (hm2 : 3 * a ≤ m + 1) (hn2 : 3 * b ≤ n + 2) (ha : 1000 ≤ a) (hb : 1000 ≤ b)
    (q : Fin n) (p : Fin m) (r : OL (gb sb) (ga sa) (off D sb sa) q p = true) :
    3 * (a * lf (LB D sb) q) + 3 * (b * lf (LA D sa) p) - 5 * a - lossFull a b sb sa ≤ VL a b D sb sa q p := by
  have jq := gb_lt sb q
  have x := h.up_a hL
  have y := h.up_b hL
  have s1 := (ord_b (D := D) h.rb).size q
  have s2 := (ord_a (D := D) h.ra).size p
  have ip : ga sa p = pl (gb sb q) 1 := ol_iff r
  rw [VL_eq ip]
  exact coarse_value_w (d := 3 * a - m) (d' := 3 * b - n) (by omega) (by omega) (lf_nonneg q) (lf_nonneg p) (by unfold dev; omega) (by rw [← ip]; unfold dev; omega) (h.xr_le hL (by omega) q) (h.yr_le hL (by omega) p)
    (by rw [rot3 (dev (ga sa) a) jq, dev_sum h.ga_lt a]; omega) (by rw [rot3 (dev (gb sb) b) jq, dev_sum (gb_lt sb) b]; omega)
    (rot3 (fun i => pos (dev (ga sa) a i)) jq).symm (rot3 (fun i => pos (dev (gb sb) b i)) jq).symm x.2 y.2 (by omega) (by omega)
theorem NearAny.value_R_w (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (hm2 : 3 * a ≤ m + 1) (hn2 : 3 * b ≤ n + 2) (ha : 1000 ≤ a) (hb : 1000 ≤ b)
    (q : Fin n) (p : Fin m) (r : OR (gb sb) (ga sa) (off D sb sa) q p = true) :
    3 * (a * rg (LB D sb) q) + 3 * (b * rg (LA D sa) p) - 5 * a - lossFull a b sb sa ≤ VR a b D sb sa q p := by
  have jq := gb_lt sb q
  have x := h.up_a hL
  have y := h.up_b hL
  have s1 := (ord_b (D := D) h.rb).size q
  have s2 := (ord_a (D := D) h.ra).size p
  have ip : ga sa p = pl (gb sb q) 1 := or_iff r
  rw [VR_eq ip]
  exact coarse_value_w (d := 3 * a - m) (d' := 3 * b - n) (by omega) (by omega) (rg_nonneg q) (rg_nonneg p) (by unfold dev; omega) (by rw [← ip]; unfold dev; omega) (h.xl_le hL (by omega) q) (h.yl_le hL (by omega) p)
    (by have := rot3 (dev (ga sa) a) jq; have := dev_sum h.ga_lt a; omega) (by have := rot3 (dev (gb sb) b) jq; have := dev_sum (gb_lt sb) b; omega)
    (by have : _ = excess (ga sa) a := rot3 (fun i => pos (dev (ga sa) a i)) jq; omega) (by have : _ = excess (gb sb) b := rot3 (fun i => pos (dev (gb sb) b i)) jq; omega) x.2 y.2 (by omega) (by omega)
/-- **The coarse structure of an optimal drawing** if at most one vertex is missing in the first part, for all `b ≥ a`. -/
theorem NearAny.coarse_w (h : NearAny L a b D sb sa) (hL : 1000000 ≤ L) (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 1) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (hab : a ≤ b)
    (ha : 1000000000 ≤ a) (hb : 1000000000 ≤ b) (hc : 4 * (crossings D : Int) ≤ tri a (3 * a - m) * tri b (3 * b - n))
    (hTV : ∀ q p, IV D sb sa q p = true → (a : Int) * b ≤ 2 * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p) :
    excess (ga sa) a = 0 ∧ excess (gb sb) b = 0 ∧ MM D sb sa ≤ 2000000 ∧ ∀ q p, IV D sb sa q p = false := by
  have hL' : 1000 ≤ L := by omega
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have x := h.up_a hL'
  have y := h.up_b hL'
  have c1 := collectX h.rb h.ra h.obb h.oaa h.oba h.oab
  have c2 := h.combine_inv
  have hd : 0 ≤ (a : Int) ∧ 0 ≤ (b : Int) := by omega
  -- the classes of wrong edges
  obtain ⟨L0, L1, L2, eL, sL, vL⟩ := split_coarse (OL (gb sb) (ga sa) (off D sb sa)) (fun q p => decide (lf (LB D sb) q ≤ 20 ∧ lf (LA D sa) p ≤ 20)) (VL a b D sb sa)
    (fun q => a * (lf (LB D sb) q + 1)) (fun p => b * (lf (LA D sa) p + 1)) (lossFull a b sb sa) (5 * a + lossFull a b sb sa) fun q p r =>
      (coarse_class_w (by omega) (by omega) (by omega) (lf_nonneg q) (lf_nonneg p) (h.value_L_w hL' hm hn hm2 hn2 (by omega) (by omega) q p r)).imp (fun k => ⟨decide_eq_true k.1, by omega⟩) fun k => k
  obtain ⟨R0, R1, R2, eR, sR, vR⟩ := split_coarse (OR (gb sb) (ga sa) (off D sb sa)) (fun q p => decide (lf (fun x y => LB D sb y x) q ≤ 20 ∧ lf (fun x y => LA D sa y x) p ≤ 20)) (VR a b D sb sa)
    (fun q => a * (lf (fun x y => LB D sb y x) q + 1)) (fun p => b * (lf (fun x y => LA D sa y x) p + 1)) (lossFull a b sb sa) (5 * a + lossFull a b sb sa) fun q p r =>
      (coarse_class_w (by omega) (by omega) (by omega) (rg_nonneg q) (rg_nonneg p) (h.value_R_w hL' hm hn hm2 hn2 (by omega) (by omega) q p r)).imp (fun k => ⟨decide_eq_true k.1, by omega⟩) fun k => k
  have op := fun q p => op_types (D := D) (sb := sb) (sa := sa) q p
  have nn := fun (O : Fin n → Fin m → Bool) q p => bi_nonneg (O q p)
  -- the parts are wrong edges
  have part : ∀ O : Fin n → Fin m → Bool, (∀ q p, bi (O q p) ≤ bi (OP D sb sa q p)) → ∀ q p, O q p = true → OP D sb sa q p = true := by
    intro O hO q p r
    have k := hO q p
    rw [bi_true r] at k
    cases g : OP D sb sa q p
    · rw [bi_false g] at k; omega
    · rfl
  have pL1 := part L1 fun q p => by have := op q p; have := eL q p; have := eR q p; have := nn L0 q p; have := nn L2 q p; have := nn (OR (gb sb) (ga sa) (off D sb sa)) q p; omega
  have pL2 := part L2 fun q p => by have := op q p; have := eL q p; have := eR q p; have := nn L0 q p; have := nn L1 q p; have := nn (OR (gb sb) (ga sa) (off D sb sa)) q p; omega
  have pR1 := part R1 fun q p => by have := op q p; have := eL q p; have := eR q p; have := nn R0 q p; have := nn R2 q p; have := nn (OL (gb sb) (ga sa) (off D sb sa)) q p; omega
  have pR2 := part R2 fun q p => by have := op q p; have := eL q p; have := eR q p; have := nn R0 q p; have := nn R1 q p; have := nn (OL (gb sb) (ga sa) (off D sb sa)) q p; omega
  -- few edges near the corners
  have z1 : ct L0 ≤ 15129 := few_corner ob oa (gb_lt sb) h.ga_lt L0 fun q p r => of_decide_eq_true (sL q p r)
  have z2 : ct R0 ≤ 15129 := few_corner ob.rev oa.rev (gb_lt sb) h.ga_lt R0 fun q p r => of_decide_eq_true (sR q p r)
  -- the number of wrong edges
  have cM : MM D sb sa = ct L0 + ct R0 + (ct L1 + ct L2 + (ct R1 + ct R2)) := by
    have k : MM D sb sa = su fun q => su fun p => bi (L0 q p) + bi (R0 q p) + (bi (L1 q p) + bi (L2 q p) + (bi (R1 q p) + bi (R2 q p))) :=
      su_congr fun q => su_congr fun p => by have := op q p; have := eL q p; have := eR q p; omega
    rw [k]; unfold ct; simp only [su_add]
  have c5 : Q4 (fun v w s t => bi (DX D sb sa v s w t)) ≤ (ct L0 + ct R0 + (ct L1 + ct L2 + (ct R1 + ct R2))) * (ct L0 + ct R0 + (ct L1 + ct L2 + (ct R1 + ct R2))) := by
    rw [← cM]
    refine Int.le_trans ?_ (Int.le_of_eq (q4_pair fun v s => bi (OP D sb sa v s)))
    refine su_le fun v => su_le fun w => su_le fun s => su_le fun t => ?_
    show bi (DX D sb sa v s w t) ≤ bi (OP D sb sa v s) * bi (OP D sb sa w t)
    rw [← bi_and]
    exact bi_le fun r => by rw [(dx_op r).1, (dx_op r).2.1]; rfl
  -- the weights
  have w1 := h.weight_b L1 pL1 ob
  have w2 := h.weight_a L2 pL2 oa
  have w3 := h.weight_b R1 pR1 ob.rev
  have w4 := h.weight_a R2 pR2 oa.rev
  have n0 := ct_nonneg L0
  have n0' := ct_nonneg R0
  have n1 := ct_nonneg L1
  have n2 := ct_nonneg L2
  have n3 := ct_nonneg R1
  have n4 := ct_nonneg R2
  have res := coarse_final (L := L) (M0 := ct L0 + ct R0) (N := ct L1 + ct L2 + (ct R1 + ct R2)) (u := a * excess (gb sb) b) (v := b * excess (ga sa) a) (s := a)
    (T := su fun q => su fun p => bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p) (by omega) c1 h.words_b_exact h.words_a_exact
    (by
      unfold lossFull at vL vR
      refine Int.le_trans ?_ c2
      have e : (5 * (a : Int) + 20 * (a * excess (gb sb) b + b * excess (ga sa) a)) * (ct L0 + ct R0) = (5 * (a : Int) + 20 * (a * excess (gb sb) b + b * excess (ga sa) a)) * ct L0 + (5 * (a : Int) + 20 * (a * excess (gb sb) b + b * excess (ga sa) a)) * ct R0 := Int.mul_add _ _ _
      omega)
    c5 (by omega) (by omega) (by omega) rfl w1 w2 w3 w4 (pairs_eq ob (gb_lt sb)) (pairs_eq oa h.ga_lt) (h.squares hL' hm (by omega) hn hn2 (by omega) (by omega)) (h.large_a hL' (by omega)) (h.large_b hL' (by omega)) hc
  -- lower bounds for the terms
  have r1 := weight_ge L1 (fun q p => a * (lf (LB D sb) q + 1)) a fun q p => by
    have := Int.mul_nonneg hd.1 (lf_nonneg (R := LB D sb) q); rw [Int.mul_add]; omega
  have r2 := weight_ge L2 (fun q p => b * (lf (LA D sa) p + 1)) a fun q p => by
    have := Int.mul_nonneg hd.2 (lf_nonneg (R := LA D sa) p); rw [Int.mul_add]; omega
  have r3 := weight_ge R1 (fun q p => a * (lf (fun x y => LB D sb y x) q + 1)) a fun q p => by
    have := Int.mul_nonneg hd.1 (lf_nonneg (R := fun x y => LB D sb y x) q); rw [Int.mul_add]; omega
  have r4 := weight_ge R2 (fun q p => b * (lf (fun x y => LA D sa y x) p + 1)) a fun q p => by
    have := Int.mul_nonneg hd.2 (lf_nonneg (R := fun x y => LA D sa y x) p); rw [Int.mul_add]; omega
  have ab0 := Int.mul_nonneg hd.1 hd.2
  have T0 : ∀ q p, 0 ≤ bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p := fun q p => bi_mul_nonneg fun r => by have := hTV q p r; omega
  have T1 := su_nonneg fun q => su_nonneg fun p => T0 q p
  have u2 := mul_self_nonneg (a * excess (gb sb) b)
  have v2 := mul_self_nonneg (b * excess (ga sa) a)
  have s0 : (0 : Int) ≤ a := by omega
  have W0 : 0 ≤ (a : Int) * ct L1 ∧ 0 ≤ (a : Int) * ct L2 ∧ 0 ≤ (a : Int) * ct R1 ∧ 0 ≤ (a : Int) * ct R2 := ⟨Int.mul_nonneg s0 n1, Int.mul_nonneg s0 n2, Int.mul_nonneg s0 n3, Int.mul_nonneg s0 n4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases (by omega : excess (ga sa) a = 0 ∨ 1 ≤ excess (ga sa) a) with g | g
    · exact g
    · exfalso
      have k1 := Int.mul_le_mul_of_nonneg_left g hd.2
      have k2 : (b : Int) * b ≤ b * excess (ga sa) a * (b * excess (ga sa) a) := Int.mul_le_mul (by omega) (by omega) hd.2 (by omega)
      have k3 : 1000000000 * (b : Int) ≤ b * b := Int.mul_le_mul_of_nonneg_right (by omega) hd.2
      omega
  · rcases (by omega : excess (gb sb) b = 0 ∨ 1 ≤ excess (gb sb) b) with g | g
    · exact g
    · exfalso
      have k1 := Int.mul_le_mul_of_nonneg_left g hd.1
      have k2 : (a : Int) * a ≤ a * excess (gb sb) b * (a * excess (gb sb) b) := Int.mul_le_mul (by omega) (by omega) hd.1 (by omega)
      have k3 : 1000000000 * (a : Int) ≤ a * a := Int.mul_le_mul_of_nonneg_right (by omega) hd.1
      omega
  · rw [cM]
    have k : (a : Int) * (ct L1 + ct L2 + (ct R1 + ct R2)) ≤ a * 1900000 := by
      rw [Int.mul_add, Int.mul_add, Int.mul_add]; omega
    have := Int.le_of_mul_le_mul_left k (by omega)
    omega
  · intro q p
    cases r : IV D sb sa q p
    · rfl
    · exfalso
      have k1 := su_ge2 T0 q p
      rw [r, bi_true (p := true) rfl, Int.one_mul] at k1
      have k2 := hTV q p r
      have k3 : 1000000000 * (a : Int) ≤ a * b := by rw [Int.mul_comm]; exact Int.mul_le_mul_of_nonneg_left (by omega) hd.1
      omega
end
end BookCrossing.Stable
