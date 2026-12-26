import BookCrossing.Sharp.Slack
/-!
# The number of crossings if there are few wrong edges, with all additional terms
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- the number of pairs whose words are not balanced -/
def UB (a : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Int :=
  ((su fun v => su fun w => bi (LB D sb v w) * bi (BR a D sb sa v w)) + su fun v => su fun w => bi (LB D sb v w) * bi (BL a D sb sa v w)) + su fun v => su fun w => bi (LB D sb v w) * bi (BO a D sb sa v w)
def UA (b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Int :=
  ((su fun s => su fun t => bi (LA D sa s t) * bi (AR b D sb sa s t)) + su fun s => su fun t => bi (LA D sa s t) * bi (AL b D sb sa s t)) + su fun s => su fun t => bi (LA D sa s t) * bi (AO b D sb sa s t)

/-- `combine_few` with the pairs whose words are not balanced because of the opposite group -/
theorem NearAny.combine_slack (h : NearAny L a b D sb sa) (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0) {C : Int} (hM : MM D sb sa ≤ C) (hI : ∀ q p, IV D sb sa q p = false) :
    4 * (su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * GL a b D sb sa q p) + 4 * (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * GR a b D sb sa q p) +
      4 * (su fun v => su fun w => bi (LB D sb v w) * bi (BO a D sb sa v w)) + 4 * (su fun s => su fun t => bi (LA D sa s t) * bi (AO b D sb sa s t)) ≤
      PBx a D sb sa + PAx b D sb sa + 4 * Q4 (NQ D sb sa) + 24 * ((2 * C + 1) * (C * C)) := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have s1 := type_split (Rb := LB D sb) (Ra := LA D sa) (OL (gb sb) (ga sa) (off D sb sa)) (HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (lam (gb sb) (ga sa) (off D sb sa)) (sig (gb sb) (ga sa) (off D sb sa))
  have s2 := type_split (Rb := fun x y => LB D sb y x) (Ra := fun x y => LA D sa y x) (OR (gb sb) (ga sa) (off D sb sa)) (HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (rho (gb sb) (ga sa) (off D sb sa)) (mu (gb sb) (ga sa) (off D sb sa))
  have MM' := MM_any (D := D) (sb := sb) (sa := sa)
  have M1 : 0 ≤ su (eb (OL (gb sb) (ga sa) (off D sb sa))) := su_nonneg (eb_nonneg _)
  have M2 : 0 ≤ su (eb (OR (gb sb) (ga sa) (off D sb sa))) := su_nonneg (eb_nonneg _)
  have p1 := pair_sum_extra ob (gb_lt sb) (fun v => -dev (ga sa) a (pl (gb sb v) 1)) (rho (gb sb) (ga sa) (off D sb sa)) (lam (gb sb) (ga sa) (off D sb sa)) (eb (OL (gb sb) (ga sa) (off D sb sa))) (eb (OR (gb sb) (ga sa) (off D sb sa))) (BO a D sb sa)
    (fun v w r => by
      have r := Bool.and_eq_true_iff.1 r
      have r' := Bool.and_eq_true_iff.1 r.2
      have r1 := of_decide_eq_true r.1
      have r2 := of_decide_eq_true r'.1
      have r3 := of_decide_eq_true r'.2
      have q1 := rho_xr (J := gb sb) (I := ga sa) (f := off D sb sa) v
      have q2 := lam_xl (J := gb sb) (I := ga sa) (f := off D sb sa) w
      omega)
    (fun v w r => by rw [ob.grp v w r]) (fun v => by have := dev_neg hX (pl_lt (gb sb v) 1); omega) (fun _ => su_nonneg fun _ => bi_nonneg _) (fun _ => su_nonneg fun _ => bi_nonneg _) (eb_nonneg _) (eb_nonneg _) (C := C) (by omega) (by omega)
  have p2 := pair_sum_extra oa h.ga_lt (fun s => -dev (gb sb) b (pl (ga sa s) 2)) (mu (gb sb) (ga sa) (off D sb sa)) (sig (gb sb) (ga sa) (off D sb sa)) (ea (OL (gb sb) (ga sa) (off D sb sa))) (ea (OR (gb sb) (ga sa) (off D sb sa))) (AO b D sb sa)
    (fun v w r => by
      have r := Bool.and_eq_true_iff.1 r
      have r' := Bool.and_eq_true_iff.1 r.2
      have r1 := of_decide_eq_true r.1
      have r2 := of_decide_eq_true r'.1
      have r3 := of_decide_eq_true r'.2
      have q1 := mu_yr (J := gb sb) (I := ga sa) (f := off D sb sa) v
      have q2 := sig_yl (J := gb sb) (I := ga sa) (f := off D sb sa) w
      omega)
    (fun v w r => by rw [oa.grp v w r]) (fun v => by have := dev_neg hY (pl_lt (ga sa v) 2); omega) (fun _ => su_nonneg fun _ => bi_nonneg _) (fun _ => su_nonneg fun _ => bi_nonneg _) (ea_nonneg _) (ea_nonneg _) (C := C) (by rw [ea_eb]; omega) (by rw [ea_eb]; omega)
  have z := terms_sum_full (IV D sb sa) ob oa (gb_lt sb) h.ga_lt (off_lt D sb sa)
  have z0 : (su fun q => su fun p => bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p) = 0 := su_zero fun q => su_zero fun p => by rw [hI, bi_false rfl, Int.zero_mul]
  rw [s1, z0] at z
  have z := (congrArg (· ≤ _) (congrArg (· + _) (congrArg (_ + ·) s2))).mp z
  have e : Q4 (NQ D sb sa) = Q4 fun v w s t => ne v w * (ne s t * PS (IV D sb sa) (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) v s w t) := rfl
  rw [← e] at z
  unfold GL GR
  rw [gval_sum, gval_sum]
  unfold PBx PAx
  simp only [Int.neg_neg] at p1 p2
  have r1 : ∀ q, rg (fun x y => LB D sb y x) q = lf (LB D sb) q := fun _ => rfl
  have r2 : ∀ q, rg (fun x y => LA D sa y x) q = lf (LA D sa) q := fun _ => rfl
  simp only [r1, r2]
  omega

/-- the main terms with additional terms -/
theorem total_num_extra {c nb na pb pa SB SA Q P NX B e2 h2 Ta Tb R wb wa ub ua o1 o2 : Int}
    (h1 : 2 * SB + 2 * SA + 4 * Q + B ≤ 4 * c + 4 * (nb * na) + 4 * NX) (h2' : nb * (2 * Ta) + pb + 4 * wb ≤ 2 * SB) (h3 : na * (2 * Tb) + pa + 4 * wa ≤ 2 * SA)
    (h4 : P + 4 * o1 + 4 * o2 ≤ pb + pa + 4 * Q + R) (h5 : ub = wb + o1) (h6 : ua = wa + o2) (h8 : 2 * nb = Tb + h2) (h9 : 2 * na = Ta + e2) : Ta * Tb + P + 4 * ub + 4 * ua + B ≤ 4 * c + R + 4 * NX + e2 * h2 := by
  have k := total_num (pb := pb + 4 * wb) (pa := pa + 4 * wa) (P := P + 4 * ub + 4 * ua) h1 (by omega) (by omega) (R := R) (by omega) h8 h9
  omega

/-- **The number of crossings if there are few wrong edges**, up to a constant, with all additional terms. -/
theorem NearAny.total_slack (h : NearAny L a b D sb sa) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0) {C : Int} (hM : MM D sb sa ≤ C) (hI : ∀ q p, IV D sb sa q p = false) :
    tri a (3 * a - m) * tri b (3 * b - n) + (4 * (su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * GL a b D sb sa q p) + 4 * (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * GR a b D sb sa q p)) +
      4 * UB a D sb sa + 4 * UA b D sb sa + (4 * Q4 (fun v w s t => bi (SR D sb sa v w s t)) + 4 * Q4 (fun v w s t => bi (SL D sb sa v w s t))) ≤
      4 * crossings D + (24 * ((2 * C + 1) * (C * C)) + 4 * (C * C) + 4) := by
  have c1 := collectN h.rb h.ra h.obb h.oaa h.oba h.oab
  have c2 := h.combine_slack hX hY hM hI
  have dp : 0 ≤ Q4 fun v w s t => bi (DP D sb sa v s w t) := su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
  have c3 : 2 * (su fun v => su fun w => bi (LB D sb v w) * su fun s => su fun t => CB D sb sa v w s t) + 2 * (su fun s => su fun t => bi (LA D sa s t) * su fun v => su fun w => CA D sb sa v w s t)
      + 4 * Q4 (NQ D sb sa) + (4 * Q4 (fun v w s t => bi (SR D sb sa v w s t)) + 4 * Q4 (fun v w s t => bi (SL D sb sa v w s t))) ≤
      4 * (crossings D : Int) + 4 * (NB D sb * NA D sa) + 4 * Q4 fun v w s t => bi (DX D sb sa v s w t) := by omega
  have k := total_num_extra c3 h.words_b_slack h.words_a_slack c2 (ub := UB a D sb sa) rfl (ua := UA b D sb sa) rfl
    (pairs_eq (ord_b (D := D) h.rb) (gb_lt sb)) (pairs_eq (ord_a (D := D) h.ra) h.ga_lt)
  have e := sqd_two h.ga_lt hX hm2
  have f := sqd_two (gb_lt sb) hY hn2
  have g : (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) ≤ 2 * 2 := Int.mul_le_mul e.2 f.2 f.1 (by omega)
  have M0 : 0 ≤ MM D sb sa := su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
  have d1 := dx_le (D := D) (sb := sb) (sa := sa)
  have d2 := Int.mul_le_mul hM hM M0 (by omega)
  omega
end
end BookCrossing.Stable
