import BookCrossing.Lower.Extra
/-!
# The losses of the wrong edges between opposite groups

At most one half of the costs of the words is needed to pay for the losses, up to a term of the order `C ^ 2 S` for at most `C ≤ S ^ 2` of these edges (`Close.half`). The loss of a single edge is small (`Close.EL_ge`, `Close.ER_ge`).
Nothing is assumed about the sizes of the groups.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {n : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool}
/-- the numbers for `over_root` at one vertex with `l` vertices before it -/
theorem over_vertex {C S l y e : Int} (hS : 1 ≤ S) (hl : 0 ≤ l) (hy : 0 ≤ y) (b1 : y * e ≤ y * C) (b2 : y * e ≤ y * (C * l)) :
    S * (4 * (y * e) - 2 * (y * (y + 1) * l)) ≤ bi (decide (l ≤ S)) * (2 * (S * (C * C))) + bi (decide (l ≤ C)) * (2 * (C * C)) := by
  have CC := mul_self_nonneg C
  have SC := Int.mul_nonneg (by omega : 0 ≤ S) CC
  by_cases g : l ≤ S
  · rw [bi_true (decide_eq_true g), Int.one_mul]
    have m : 4 * (y * e) - 2 * (y * (y + 1) * l) ≤ 2 * (C * C) := by
      rcases (by omega : l = 0 ∨ 1 ≤ l) with f | f
      · rw [f, Int.mul_zero, Int.mul_zero] at b2
        rw [f, Int.mul_zero]; omega
      · have b3 := Int.mul_le_mul_of_nonneg_left f (Int.mul_nonneg hy (by omega : 0 ≤ y + 1))
        have b4 := mul_self_nonneg (y - C)
        grind
    have := Int.mul_le_mul_of_nonneg_left m (by omega : 0 ≤ S)
    have := Int.mul_nonneg (bi_nonneg (decide (l ≤ C))) (by omega : 0 ≤ 2 * (C * C))
    grind
  · rw [bi_false (decide_eq_false g), Int.zero_mul, Int.zero_add]
    by_cases f : l ≤ C
    · rw [bi_true (decide_eq_true f), Int.one_mul]
      have b3 := Int.mul_le_mul_of_nonneg_left (by omega : S ≤ l) (Int.mul_nonneg (by omega : 0 ≤ S) (mul_self_nonneg y))
      have b4 := mul_self_nonneg (S * y - C)
      have b5 := Int.mul_le_mul_of_nonneg_left b1 (by omega : 0 ≤ S)
      have b6 := Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ S) hy) hl
      grind
    · rw [bi_false (decide_eq_false f), Int.zero_mul]
      have m : 4 * (y * e) - 2 * (y * (y + 1) * l) ≤ 0 := by
        rcases (by omega : y = 0 ∨ 1 ≤ y) with r | r
        · rw [r]; omega
        · have b3 := Int.mul_le_mul_of_nonneg_left (by omega : C ≤ l) hy
          have b4 := Int.mul_nonneg (Int.mul_nonneg hy (by omega : 0 ≤ y - 1)) hl
          grind
      have := Int.mul_le_mul_of_nonneg_left m (by omega : 0 ≤ S)
      omega
/-- **The error** is of the order `C ^ 2 S` if there are at most `C ≤ S ^ 2` wrong edges. -/
theorem over_root (o : Ord J R) (hJ : ∀ w, J w < 3) {E Y : Fin n → Int} (hE : ∀ v, 0 ≤ E v) (hY : ∀ v, 0 ≤ Y v) {C S : Int} (hC : su E ≤ C) (hS : 1 ≤ S) (hCS : C ≤ S * S) :
    over R E Y ≤ 36 * (C * C * S) := by
  have C0 : 0 ≤ C := Int.le_trans (su_nonneg hE) hC
  have CC := mul_self_nonneg C
  have k : ∀ w, S * (su fun v => bi (R v w) * (4 * (E v * Y w) - 2 * (Y w * (Y w + 1)))) ≤ bi (decide (lf R w ≤ S)) * (2 * (S * (C * C))) + bi (decide (lf R w ≤ C)) * (2 * (C * C)) := by
    intro w
    have e : (su fun v => bi (R v w) * (4 * (E v * Y w) - 2 * (Y w * (Y w + 1)))) = 4 * (Y w * su fun v => bi (R v w) * E v) - 2 * (Y w * (Y w + 1) * lf R w) := by
      unfold lf
      rw [← su_smul, ← su_smul, ← su_smul, ← su_smul, ← su_sub]
      exact su_congr fun v => by grind
    rw [e]
    have a1 : (su fun v => bi (R v w) * E v) ≤ C := Int.le_trans (su_le fun v => by have := Int.mul_le_mul_of_nonneg_right (bi_01 (R v w)).2 (hE v); omega) hC
    have a2 : (su fun v => bi (R v w) * E v) ≤ C * lf R w := by
      unfold lf
      rw [← su_smul]
      refine su_le fun v => ?_
      rw [Int.mul_comm C]
      exact bi_mul_le fun _ => Int.le_trans (su_ge hE v) hC
    exact over_vertex hS (lf_nonneg w) (hY w) (Int.mul_le_mul_of_nonneg_left a1 (hY w)) (Int.mul_le_mul_of_nonneg_left a2 (hY w))
  have k := su_le k
  rw [su_smul, su_add, su_smul', su_smul'] at k
  have h1 := Int.mul_le_mul_of_nonneg_right (few_before o hJ (by omega : 0 ≤ S)) (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) (Int.mul_nonneg (by omega : 0 ≤ S) CC))
  have h2 := Int.mul_le_mul_of_nonneg_right (few_before o hJ C0) (by omega : 0 ≤ 2 * (C * C))
  refine Int.le_of_mul_le_mul_left (a := S) ?_ (by omega)
  have k : S * over R E Y ≤ _ := k
  have p1 := Int.mul_le_mul_of_nonneg_left hCS CC
  have p2 := Int.mul_le_mul_of_nonneg_left hS (by omega : 0 ≤ S)
  have p3 := Int.mul_le_mul_of_nonneg_left (by omega : S ≤ S * S) CC
  have p4 := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ S * S) CC
  grind
/-- the losses of at most `C` edges, if every loss costs something for all vertices before -/
theorem loss_part (o : Ord J R) (hJ : ∀ w, J w < 3) {E Y : Fin n → Int} (hE : ∀ v, 0 ≤ E v) (hY : ∀ v, 0 ≤ Y v) {C S : Int} (hC : su E ≤ C) (hS : 1 ≤ S) (hCS : C ≤ S * S) :
    16 * (su fun v => E v * su fun w => bi (R v w) * Y w) ≤ (su fun v => su fun w => bi (R v w) * (2 * (Y w * (Y w + 1)))) + 1152 * (C * C * S) := by
  have k := over_root o hJ (E := fun v => 4 * E v) (Y := Y) (fun v => by have := hE v; omega) hY (C := 4 * C) (S := 2 * S) (by rw [su_smul]; omega) (by omega) (by
    have : 2 * S * (2 * S) = 4 * (S * S) := by grind
    omega)
  have e : over R (fun v => 4 * E v) Y = 16 * (su fun v => E v * su fun w => bi (R v w) * Y w) - su fun v => su fun w => bi (R v w) * (2 * (Y w * (Y w + 1))) := by
    unfold over
    rw [su_comm fun w v => bi (R v w) * (4 * (4 * E v * Y w) - 2 * (Y w * (Y w + 1))), ← su_smul, ← su_sub]
    refine su_congr fun v => ?_
    rw [← su_smul, ← su_smul, ← su_sub]
    exact su_congr fun w => by grind
  have e2 : 4 * C * (4 * C) * (2 * S) = 32 * (C * C * S) := by grind
  rw [e, e2] at k
  omega
/-- the loss of a single edge -/
theorem loss_one (o : Ord J R) (hJ : ∀ w, J w < 3) {Y : Fin n → Int} (hY : ∀ v, 0 ≤ Y v) (q : Fin n) {K S : Int} (hK : 0 ≤ K) (hS : 1 ≤ S) (hKS : K ≤ S * S) :
    16 * (K * su fun w => bi (R q w) * Y w) ≤ (su fun v => su fun w => bi (R v w) * (2 * (Y w * (Y w + 1)))) + 1152 * (K * K * S) := by
  have k := loss_part o hJ (E := fun v => bi (decide (q = v)) * K) (Y := Y) (fun v => Int.mul_nonneg (bi_nonneg _) (by omega)) hY (C := K) (by rw [su_smul', su_eq1]; omega) hS hKS
  have e : (su fun v => bi (decide (q = v)) * K * su fun w => bi (R v w) * Y w) = K * su fun w => bi (R q w) * Y w := by
    rw [← su_eq q fun v => K * su fun w => bi (R v w) * Y w]
    exact su_congr fun v => Int.mul_assoc _ _ _
  rwa [e] at k
/-- the loss compared with the free part -/
theorem loss_free (e y : Fin n → Int) (he : ∀ v w, R v w = true → e v = e w) (q : Fin n) :
    (su fun w => bi (R q w) * y w) + rg R q * e q ≤ su fun w => bi (R q w) * pos (e w + y w) := by
  unfold rg
  rw [← su_smul', ← su_add]
  refine su_le fun w => ?_
  rw [← Int.mul_add]
  exact bi_mul_le fun r => by rw [he q w r]; have := le_pos (e w + y w); omega
end

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-! the numbers of wrong edges that are not free -/
def lamP (a : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (w : Fin n) : Int := pos (dev (ga sa) a (pl (gb sb w) 1) + lam (gb sb) (ga sa) (off D sb sa) w)
def rhoP (a : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (w : Fin n) : Int := pos (dev (ga sa) a (pl (gb sb w) 1) + rho (gb sb) (ga sa) (off D sb sa) w)
def sigP (b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (t : Fin m) : Int := pos (dev (gb sb) b (pl (ga sa t) 2) + sig (gb sb) (ga sa) (off D sb sa) t)
def muP (b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (t : Fin m) : Int := pos (dev (gb sb) b (pl (ga sa t) 2) + mu (gb sb) (ga sa) (off D sb sa) t)
/-- the costs of all words -/
def TB (a : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Int := su fun v => su fun w => bi (LB D sb v w) * XB D sb sa a v w
def TA (b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Int := su fun s => su fun t => bi (LA D sa s t) * XA D sb sa b s t
theorem TB_nonneg : 0 ≤ TB a D sb sa := su_nonneg fun _ => su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (W3_nonneg _ _)
theorem T_le : TB a D sb sa + TA b D sb sa ≤ surplus D sb sa a b := by
  have := surplus_parts (D := D) (sb := sb) (sa := sa) (a := a) (b := b)
  unfold surplus TB TA; omega

theorem pos_part {e x y : Int} (hx : 0 ≤ x) : 2 * (pos (e + y) * (pos (e + y) + 1)) ≤ 2 * ((e + x + y) * (e + x + y + 1)) := by
  rcases (by omega : e + y ≤ 0 ∨ 1 ≤ e + y) with g | g
  · rw [pos_of_neg g]
    have := mul_succ_nonneg (e + x + y); omega
  · rw [pos_of_nonneg (by omega)]
    have := Int.mul_le_mul (by omega : e + y ≤ e + x + y) (by omega : e + y + 1 ≤ e + x + y + 1) (by omega) (by omega)
    omega
theorem Close.XB_mid (h : Close L a b D sb sa) {v w : Fin n} (r : LB D sb v w = true) :
    2 * ((dev (ga sa) a (pl (gb sb v) 1) + rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w) * (dev (ga sa) a (pl (gb sb v) 1) + rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w + 1)) ≤ XB D sb sa a v w := by
  rw [h.XB_eq r]
  have h1 := mul_succ_nonneg (dev (ga sa) a (gb sb v) - (rho (gb sb) (ga sa) (off D sb sa) v + rho' (gb sb) (ga sa) (off D sb sa) v) + lam' (gb sb) (ga sa) (off D sb sa) w)
  have h2 := mul_succ_nonneg (dev (ga sa) a (pl (gb sb v) 2) - (lam' (gb sb) (ga sa) (off D sb sa) w + lam (gb sb) (ga sa) (off D sb sa) w) + rho' (gb sb) (ga sa) (off D sb sa) v)
  unfold wt3; omega
theorem Close.XA_mid (h : Close L a b D sb sa) {s t : Fin m} (r : LA D sa s t = true) :
    2 * ((dev (gb sb) b (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t) * (dev (gb sb) b (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t + 1)) ≤ XA D sb sa b s t := by
  rw [h.XA_eq r]
  have h1 := mul_succ_nonneg (dev (gb sb) b (ga sa s) - (sig' (gb sb) (ga sa) (off D sb sa) t + sig (gb sb) (ga sa) (off D sb sa) t) + mu' (gb sb) (ga sa) (off D sb sa) s)
  have h2 := mul_succ_nonneg (dev (gb sb) b (pl (ga sa s) 1) - (mu (gb sb) (ga sa) (off D sb sa) s + mu' (gb sb) (ga sa) (off D sb sa) s) + sig' (gb sb) (ga sa) (off D sb sa) t)
  unfold wt3; omega
/-- the words pay for the four kinds of losses -/
theorem Close.words_pay (h : Close L a b D sb sa) :
    (su fun v => su fun w => bi (LB D sb v w) * (2 * (lamP a D sb sa w * (lamP a D sb sa w + 1)))) ≤ TB a D sb sa ∧
    (su fun v => su fun w => bi (LB D sb w v) * (2 * (rhoP a D sb sa w * (rhoP a D sb sa w + 1)))) ≤ TB a D sb sa ∧
    (su fun v => su fun w => bi (LA D sa v w) * (2 * (sigP b D sb sa w * (sigP b D sb sa w + 1)))) ≤ TA b D sb sa ∧
    (su fun v => su fun w => bi (LA D sa w v) * (2 * (muP b D sb sa w * (muP b D sb sa w + 1)))) ≤ TA b D sb sa := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have eb := fun v => edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) v
  have ea := fun v => edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) v
  refine ⟨su_le fun v => su_le fun w => bi_mul_le fun r => ?_, ?_, su_le fun v => su_le fun w => bi_mul_le fun r => ?_, ?_⟩
  · refine Int.le_trans ?_ (h.XB_mid r)
    unfold lamP
    rw [ob.grp v w r]
    exact pos_part (eb v).1
  · unfold TB
    rw [su_comm fun v w => bi (LB D sb v w) * XB D sb sa a v w]
    refine su_le fun v => su_le fun w => bi_mul_le fun r => ?_
    refine Int.le_trans ?_ (h.XB_mid r)
    unfold rhoP
    have := pos_part (e := dev (ga sa) a (pl (gb sb w) 1)) (y := rho (gb sb) (ga sa) (off D sb sa) w) (eb v).2.2.1
    rwa [show dev (ga sa) a (pl (gb sb w) 1) + rho (gb sb) (ga sa) (off D sb sa) w + lam (gb sb) (ga sa) (off D sb sa) v = dev (ga sa) a (pl (gb sb w) 1) + lam (gb sb) (ga sa) (off D sb sa) v + rho (gb sb) (ga sa) (off D sb sa) w by omega]
  · refine Int.le_trans ?_ (h.XA_mid r)
    unfold sigP
    rw [oa.grp v w r]
    exact pos_part (ea v).1
  · unfold TA
    rw [su_comm fun v w => bi (LA D sa v w) * XA D sb sa b v w]
    refine su_le fun v => su_le fun w => bi_mul_le fun r => ?_
    refine Int.le_trans ?_ (h.XA_mid r)
    unfold muP
    have := pos_part (e := dev (gb sb) b (pl (ga sa w) 2)) (y := mu (gb sb) (ga sa) (off D sb sa) w) (ea v).2.2.1
    rwa [show dev (gb sb) b (pl (ga sa w) 2) + mu (gb sb) (ga sa) (off D sb sa) w + sig (gb sb) (ga sa) (off D sb sa) v = dev (gb sb) b (pl (ga sa w) 2) + sig (gb sb) (ga sa) (off D sb sa) v + mu (gb sb) (ga sa) (off D sb sa) w by omega]

/-- the loss of an edge with `f = 2` -/
theorem Close.GL_le (h : Close L a b D sb sa) (q : Fin n) (p : Fin m) :
    GL a b D sb sa q p ≤ EL D sb sa q p + (su fun w => bi (LB D sb q w) * lamP a D sb sa w) + su fun t => bi (LA D sa p t) * sigP b D sb sa t := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have f1 : (su fun w => bi (LB D sb q w) * lam (gb sb) (ga sa) (off D sb sa) w) + rg (LB D sb) q * dev (ga sa) a (pl (gb sb q) 1) ≤ su fun w => bi (LB D sb q w) * lamP a D sb sa w :=
    loss_free (fun v => dev (ga sa) a (pl (gb sb v) 1)) (lam (gb sb) (ga sa) (off D sb sa)) (fun v w r => by rw [ob.grp v w r]) q
  have f2 : (su fun w => bi (LA D sa p w) * sig (gb sb) (ga sa) (off D sb sa) w) + rg (LA D sa) p * dev (gb sb) b (pl (ga sa p) 2) ≤ su fun w => bi (LA D sa p w) * sigP b D sb sa w :=
    loss_free (fun v => dev (gb sb) b (pl (ga sa v) 2)) (sig (gb sb) (ga sa) (off D sb sa)) (fun v w r => by rw [oa.grp v w r]) p
  unfold GL gval EL
  dsimp only
  rw [Int.mul_neg, Int.mul_neg]
  omega
/-- the loss of an edge with `f = 1` -/
theorem Close.GR_le (h : Close L a b D sb sa) (q : Fin n) (p : Fin m) :
    GR a b D sb sa q p ≤ ER D sb sa q p + (su fun w => bi (LB D sb w q) * rhoP a D sb sa w) + su fun t => bi (LA D sa t p) * muP b D sb sa t := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have f1 : (su fun w => bi (LB D sb w q) * rho (gb sb) (ga sa) (off D sb sa) w) + rg (fun x y => LB D sb y x) q * dev (ga sa) a (pl (gb sb q) 1) ≤ su fun w => bi (LB D sb w q) * rhoP a D sb sa w :=
    loss_free (fun v => dev (ga sa) a (pl (gb sb v) 1)) (rho (gb sb) (ga sa) (off D sb sa)) (fun v w r => by rw [ob.grp w v r]) q
  have f2 : (su fun w => bi (LA D sa w p) * mu (gb sb) (ga sa) (off D sb sa) w) + rg (fun x y => LA D sa y x) p * dev (gb sb) b (pl (ga sa p) 2) ≤ su fun w => bi (LA D sa w p) * muP b D sb sa w :=
    loss_free (fun v => dev (gb sb) b (pl (ga sa v) 2)) (mu (gb sb) (ga sa) (off D sb sa)) (fun v w r => by rw [oa.grp w v r]) p
  unfold GR gval ER
  dsimp only
  rw [Int.mul_neg, Int.mul_neg]
  omega
/-- **The value of an edge with `f = 2`** is at least `GL`, up to a small loss. -/
theorem Close.EL_ge (h : Close L a b D sb sa) (q : Fin n) (p : Fin m) {K S : Int} (hK : 0 ≤ K) (hS : 1 ≤ S) (hKS : K ≤ S * S) :
    16 * (K * GL a b D sb sa q p) ≤ 16 * (K * EL D sb sa q p) + surplus D sb sa a b + 2304 * (K * K * S) := by
  have w := h.words_pay
  have t := T_le (D := D) (sb := sb) (sa := sa) (a := a) (b := b)
  have k1 := loss_one (ord_b (D := D) h.rb) (gb_lt sb) (Y := lamP a D sb sa) (fun _ => pos_nonneg _) q hK hS hKS
  have k2 := loss_one (ord_a (D := D) h.ra) h.ga_lt (Y := sigP b D sb sa) (fun _ => pos_nonneg _) p hK hS hKS
  have e := Int.mul_le_mul_of_nonneg_left (h.GL_le q p) (by omega : 0 ≤ K)
  rw [Int.mul_add, Int.mul_add] at e
  omega
theorem side_nonneg (O : Fin n → Fin m → Bool) : 0 ≤ side D sb sa O := su_nonneg fun v => su_nonneg fun w => Int.mul_nonneg (bi_nonneg _) (by
  have e1 := edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) v
  have e2 := edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) w
  exact Int.add_nonneg (Int.mul_nonneg e1.2.1 (eb_nonneg _ _)) (Int.mul_nonneg (eb_nonneg _ _) e2.2.2.2))
/-- sums over a set of edges, with losses that belong to the ends -/
theorem ends_sum (O : Fin n → Fin m → Bool) (V W : Fin n → Fin m → Int) (A : Fin n → Int) (B : Fin m → Int) (h : ∀ q p, V q p ≤ W q p + A q + B p) :
    (su fun q => su fun p => bi (O q p) * V q p) ≤ (su fun q => su fun p => bi (O q p) * W q p) + (su fun q => eb O q * A q) + su fun p => ea O p * B p := by
  have e1 : (su fun q => eb O q * A q) = su fun q => su fun p => bi (O q p) * A q := su_congr fun q => (su_smul' _ _).symm
  have e2 : (su fun p => ea O p * B p) = su fun q => su fun p => bi (O q p) * B p := by
    rw [su_comm fun q p => bi (O q p) * B p]; exact su_congr fun p => (su_smul' _ _).symm
  rw [e1, e2, ← su_add, ← su_add]
  refine su_le fun q => ?_
  rw [← su_add, ← su_add]
  refine su_le fun p => ?_
  rw [← Int.mul_add, ← Int.mul_add]
  exact bi_mul_le fun _ => h q p

/-- **The number of crossings with one half of the surplus.** -/
theorem Close.half (h : Close L a b D sb sa) (hI : ∀ q p, IV D sb sa q p = false) {R S : Int} (hM : MM D sb sa ≤ R) (hS : 1 ≤ S) (hRS : R ≤ S * S) :
    2 * (tri a (3 * a - m) * tri b (3 * b - n)) + 8 * (su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * GL a b D sb sa q p) + 8 * (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * GR a b D sb sa q p)
      + surplus D sb sa a b ≤
      8 * crossings D + 8 * Q4 (fun v w s t => bi (DX D sb sa v s w t)) + 2 * ((sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n))) + 2304 * (R * R * S) := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have k := h.parts hI
  have w := h.words_pay
  have t := T_le (D := D) (sb := sb) (sa := sa) (a := a) (b := b)
  have cM := ct_types (D := D) (sb := sb) (sa := sa)
  have cL := ct_nonneg (OL (gb sb) (ga sa) (off D sb sa))
  have cR := ct_nonneg (OR (gb sb) (ga sa) (off D sb sa))
  have l1 := loss_part ob (gb_lt sb) (E := eb (OL (gb sb) (ga sa) (off D sb sa))) (Y := lamP a D sb sa) (eb_nonneg _) (fun _ => pos_nonneg _) (C := R) (by show ct _ ≤ R; omega) hS hRS
  have l2 := loss_part ob.rev (gb_lt sb) (E := eb (OR (gb sb) (ga sa) (off D sb sa))) (Y := rhoP a D sb sa) (eb_nonneg _) (fun _ => pos_nonneg _) (C := R) (by show ct _ ≤ R; omega) hS hRS
  have l3 := loss_part oa h.ga_lt (E := ea (OL (gb sb) (ga sa) (off D sb sa))) (Y := sigP b D sb sa) (ea_nonneg _) (fun _ => pos_nonneg _) (C := R) (by rw [ea_eb]; show ct _ ≤ R; omega) hS hRS
  have l4 := loss_part oa.rev h.ga_lt (E := ea (OR (gb sb) (ga sa) (off D sb sa))) (Y := muP b D sb sa) (ea_nonneg _) (fun _ => pos_nonneg _) (C := R) (by rw [ea_eb]; show ct _ ≤ R; omega) hS hRS
  have s1 := ends_sum (OL (gb sb) (ga sa) (off D sb sa)) _ _ _ _ h.GL_le
  have s2 := ends_sum (OR (gb sb) (ga sa) (off D sb sa)) _ _ _ _ h.GR_le
  have d1 := side_nonneg (D := D) (sb := sb) (sa := sa) (OL (gb sb) (ga sa) (off D sb sa))
  have d2 := side_nonneg (D := D) (sb := sb) (sa := sa) (OR (gb sb) (ga sa) (off D sb sa))
  have d3 := q4_nonneg (F := fun v w s t => DP D sb sa v s w t)
  unfold gL gR at k
  omega
end
end BookCrossing.Stable
