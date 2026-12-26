import BookCrossing.Sharp.Terms
/-!
# The coarse structure of an optimal drawing

A drawing close to the normal drawing with at most as many crossings as the construction has only a bounded number of wrong edges between opposite groups,
no group that is too large, and no pair in the wrong order. Here the quotient of `m` and `n` is bounded.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem coarse_sum {A B C G H P Q R ay bx xy al bl lx ly l l' x y a b X Y : Int} (c : -(2 * P + 2 * xy + (y + 2) + 1) ≤ C) (t1 : Q - 2 * bx ≤ A) (t2 : R - 2 * ay ≤ B)
    (t3 : al - lx - 2 * l ≤ G) (t4 : bl - ly - 2 * l' ≤ H) (t5 : 100 * lx ≤ al) (t6 : 100 * ly ≤ bl) (t7 : 1000 * l ≤ al) (t8 : 1000 * l' ≤ bl) (hX : 100 * X ≤ al) (hY : 100 * Y ≤ bl)
    (u1 : 100 * xy ≤ bx) (u2 : 1000 * x ≤ bx) (u3 : 1000 * y ≤ ay) (u4 : P ≤ xy + 2 * x + 2 * y + 4) (w1 : -a ≤ R) (w2 : -b ≤ Q) (q1 : 0 ≤ ay) (q2 : 0 ≤ bx) (al0 : 0 ≤ al) (bl0 : 0 ≤ bl)
    (ha : 1000 ≤ a) (hb : 1000 ≤ b) :
    3 * al + 3 * bl - 5 * (a + b) - 20 * (ay + bx) ≤ 4 * A + 4 * B + 4 * C + 4 * G + 4 * H - 8 * X - 8 * Y := by
  have s1 : -(ay + bx + a) ≤ 10 * C := by
    clear t1 t2 t3 t4 t5 t6 t7 t8 hX hY w1 w2 al0 bl0 hb
    omega
  have s2 : 9 * al ≤ 10 * G := by clear c t1 t2 t4 t6 t8 hY u1 u2 u3 u4 w1 w2; omega
  have s3 : 9 * bl ≤ 10 * H := by clear c t1 t2 t3 t5 t7 hX u1 u2 u3 u4 w1 w2; omega
  have s4 : -(2 * (ay + bx)) - a - b ≤ A + B := by clear c t3 t4 t5 t6 t7 t8 hX hY u1 u2 u3 u4; omega
  clear c t1 t2 t3 t4 t5 t6 t7 t8 u1 u2 u3 u4 w1 w2
  omega

/-- the value of an edge between opposite groups, up to terms of the size of a group -/
theorem coarse_value {a b l r l' r' h0 h1 h2 e0 e1 e2 X Y d d' x y : Int} (ha : 1000 ≤ a) (hb : 1000 ≤ b) (hl : 0 ≤ l) (hl' : 0 ≤ l')
    (s : l + r + 1 = b + h0) (s' : l' + r' + 1 = a + e1) (hX : 100 * X ≤ a * l) (hY : 100 * Y ≤ b * l')
    (e : e0 + e1 + e2 = -d) (h : h0 + h1 + h2 = -d') (hx : x = pos e0 + pos e1 + pos e2) (hy : y = pos h0 + pos h1 + pos h2) (hxa : 100 * x ≤ a) (hyb : 100 * y ≤ b)
    (hd : 0 ≤ d ∧ d ≤ 2) (hd' : 0 ≤ d' ∧ d' ≤ 2) :
    3 * (a * l) + 3 * (b * l') - 5 * (a + b) - 20 * (a * y + b * x) ≤ valn a b l r l' r' h0 h1 h2 e0 e1 e2 X Y := by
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
  have t1 : b * (-1) - 2 * (b * x) ≤ b * (e2 + 1 - x1) := by
    have p1 := Int.mul_nonneg (by omega : 0 ≤ b) (by omega : 0 ≤ (e2 + 1 - x1) - (-1 - 2 * x)); grind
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
  exact coarse_sum c t1 t2 t3 t4 t5 t6 t7 t8 hX hY u1 u2 u3 u4 (by omega) (by omega) q1 q2 al bl ha hb

theorem coarse_class {a b l l' K V : Int} (ha : 1000 ≤ a) (hb : 1000 ≤ b) (hab : a ≤ 3 * b) (hba : b ≤ 3 * a) (hl : 0 ≤ l) (hl' : 0 ≤ l')
    (hV : 3 * (a * l) + 3 * (b * l') - 5 * (a + b) - K ≤ V) : ((l ≤ 20 ∧ l' ≤ 20) ∧ 0 ≤ V + 5 * (a + b) + K) ∨ a * (l + 1) - K ≤ V ∨ b * (l' + 1) - K ≤ V := by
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
theorem VL_eq {q : Fin n} {p : Fin m} (ip : ga sa p = pl (gb sb q) 1) :
    VL a b D sb sa q p = valn a b (lf (LB D sb) q) (rg (LB D sb) q) (lf (LA D sa) p) (rg (LA D sa) p) (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 1)) (dev (gb sb) b (pl (gb sb q) 2))
      (dev (ga sa) a (gb sb q)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (pl (gb sb q) 2))
      (su fun w => bi (LB D sb w q) * xr (gb sb) (ga sa) (off D sb sa) w) (su fun t => bi (LA D sa t p) * yr (gb sb) (ga sa) (off D sb sa) t) := by
  have pp := pl_12 (gb_lt sb q)
  unfold VL edgeVal valn HL
  dsimp only
  rw [ip, pp.1, pp.2.1]
  unfold dev
  simp only [add_sub_self]
theorem VR_eq {q : Fin n} {p : Fin m} (ip : ga sa p = pl (gb sb q) 1) :
    VR a b D sb sa q p = valn a b (rg (LB D sb) q) (lf (LB D sb) q) (rg (LA D sa) p) (lf (LA D sa) p) (dev (gb sb) b (gb sb q)) (dev (gb sb) b (pl (gb sb q) 2)) (dev (gb sb) b (pl (gb sb q) 1))
      (dev (ga sa) a (pl (gb sb q) 2)) (dev (ga sa) a (pl (gb sb q) 1)) (dev (ga sa) a (gb sb q))
      (su fun w => bi (LB D sb q w) * xl (gb sb) (ga sa) (off D sb sa) w) (su fun t => bi (LA D sa p t) * yl (gb sb) (ga sa) (off D sb sa) t) := by
  have pp := pl_12 (gb_lt sb q)
  unfold VR edgeVal valn HR
  dsimp only
  rw [ip, pp.2.1]
  unfold dev
  simp only [add_sub_self]
  rfl
theorem NearAny.value_L (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (ha : 1000 ≤ a) (hb : 1000 ≤ b)
    (q : Fin n) (p : Fin m) (r : OL (gb sb) (ga sa) (off D sb sa) q p = true) :
    3 * (a * lf (LB D sb) q) + 3 * (b * lf (LA D sa) p) - 5 * (a + b) - lossFull a b sb sa ≤ VL a b D sb sa q p := by
  have jq := gb_lt sb q
  have x := h.up_a hL
  have y := h.up_b hL
  have s1 := (ord_b (D := D) h.rb).size q
  have s2 := (ord_a (D := D) h.ra).size p
  have ip : ga sa p = pl (gb sb q) 1 := ol_iff r
  rw [VL_eq ip]
  exact coarse_value (d := 3 * a - m) (d' := 3 * b - n) (by omega) (by omega) (lf_nonneg q) (lf_nonneg p) (by unfold dev; omega) (by rw [← ip]; unfold dev; omega) (h.xr_le hL (by omega) q) (h.yr_le hL (by omega) p)
    (by rw [rot3 (dev (ga sa) a) jq, dev_sum h.ga_lt a]; omega) (by rw [rot3 (dev (gb sb) b) jq, dev_sum (gb_lt sb) b]; omega)
    (rot3 (fun i => pos (dev (ga sa) a i)) jq).symm (rot3 (fun i => pos (dev (gb sb) b i)) jq).symm x.2 y.2 (by omega) (by omega)
theorem NearAny.value_R (h : NearAny L a b D sb sa) (hL : 1000 ≤ L) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (ha : 1000 ≤ a) (hb : 1000 ≤ b)
    (q : Fin n) (p : Fin m) (r : OR (gb sb) (ga sa) (off D sb sa) q p = true) :
    3 * (a * rg (LB D sb) q) + 3 * (b * rg (LA D sa) p) - 5 * (a + b) - lossFull a b sb sa ≤ VR a b D sb sa q p := by
  have jq := gb_lt sb q
  have x := h.up_a hL
  have y := h.up_b hL
  have s1 := (ord_b (D := D) h.rb).size q
  have s2 := (ord_a (D := D) h.ra).size p
  have ip : ga sa p = pl (gb sb q) 1 := or_iff r
  rw [VR_eq ip]
  exact coarse_value (d := 3 * a - m) (d' := 3 * b - n) (by omega) (by omega) (rg_nonneg q) (rg_nonneg p) (by unfold dev; omega) (by rw [← ip]; unfold dev; omega) (h.xl_le hL (by omega) q) (h.yl_le hL (by omega) p)
    (by have := rot3 (dev (ga sa) a) jq; have := dev_sum h.ga_lt a; omega) (by have := rot3 (dev (gb sb) b) jq; have := dev_sum (gb_lt sb) b; omega)
    (by have : _ = excess (ga sa) a := rot3 (fun i => pos (dev (ga sa) a i)) jq; omega) (by have : _ = excess (gb sb) b := rot3 (fun i => pos (dev (gb sb) b i)) jq; omega) x.2 y.2 (by omega) (by omega)
end

/-! ## Few edges near the corners -/
section
variable {n m : Nat}
theorem few_first {J : Fin n → Nat} {R : Fin n → Fin n → Bool} (o : Ord J R) (hJ : ∀ w, J w < 3) : (su fun q => bi (decide (lf R q ≤ 20))) ≤ 123 := by
  have one : ∀ c, (su fun q => bi (decide (lf R q ≤ 20) && Nat.beq (J q) c)) ≤ 41 := by
    intro c
    have h1 := o.rank (fun q => decide (lf R q ≤ 20) && Nat.beq (J q) c) c fun q r => beq_iff.1 (Bool.and_eq_true_iff.1 r).2
    have h2 : (su fun q => bi (decide (lf R q ≤ 20) && Nat.beq (J q) c) * (2 * lf R q + 1)) ≤ su fun q => bi (decide (lf R q ≤ 20) && Nat.beq (J q) c) * 41 := by
      refine su_le fun q => bi_mul_le fun r => ?_
      have := of_decide_eq_true (Bool.and_eq_true_iff.1 r).1
      omega
    rw [su_smul'] at h2
    have h0 : 0 ≤ su fun q => bi (decide (lf R q ≤ 20) && Nat.beq (J q) c) := su_nonneg fun _ => bi_nonneg _
    generalize (su fun q => bi (decide (lf R q ≤ 20) && Nat.beq (J q) c)) = s at *
    rcases (by omega : s ≤ 41 ∨ 42 ≤ s) with g | g
    · exact g
    · have := Int.mul_le_mul_of_nonneg_right g h0; omega
  have h0 := one 0
  have h1 := one 1
  have h2 := one 2
  have e : (su fun q => bi (decide (lf R q ≤ 20))) = (su fun q => bi (decide (lf R q ≤ 20) && Nat.beq (J q) 0)) + (su fun q => bi (decide (lf R q ≤ 20) && Nat.beq (J q) 1)) + su fun q => bi (decide (lf R q ≤ 20) && Nat.beq (J q) 2) := by
    rw [← su_add, ← su_add]
    refine su_congr fun q => ?_
    have := three_groups (hJ q)
    rw [bi_and, bi_and, bi_and, ← Int.mul_add, ← Int.mul_add, this, Int.mul_one]
  omega
theorem few_corner {J : Fin n → Nat} {I : Fin m → Nat} {Rb : Fin n → Fin n → Bool} {Ra : Fin m → Fin m → Bool} (hb : Ord J Rb) (ha : Ord I Ra) (hJ : ∀ w, J w < 3) (hI : ∀ w, I w < 3)
    (O : Fin n → Fin m → Bool) (h : ∀ q p, O q p = true → lf Rb q ≤ 20 ∧ lf Ra p ≤ 20) : ct O ≤ 15129 := by
  have h1 : ct O ≤ su fun q => su fun p => bi (decide (lf Rb q ≤ 20)) * bi (decide (lf Ra p ≤ 20)) := by
    refine su_le fun q => su_le fun p => ?_
    rw [← bi_and]
    refine bi_le fun r => ?_
    obtain ⟨r1, r2⟩ := h q p r
    rw [decide_eq_true r1, decide_eq_true r2]; rfl
  rw [su_mul] at h1
  have := Int.mul_le_mul (few_first hb hJ) (few_first ha hI) (su_nonneg fun _ => bi_nonneg _) (by omega)
  omega
end
end BookCrossing.Stable
