import BookCrossing.Value.Loss
/-!
# Few wrong edges, and groups that are not too large

If the drawing has at most as many crossings as the construction, and if `a / b` is bounded, then the number of wrong edges between opposite groups is bounded, and no group is larger than `a` or `b`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- as `final_ineq_any`, with the squares of the surplus -/
theorem final_ineq_size {a b L c nb na pb pa SB SA Q M ML MR W1 W2 A1 A2 e2 h2 x y Ta Tb K R : Int} (hL : 1000000 ≤ L)
    (h1 : 2 * SB + 2 * SA + 4 * Q ≤ 4 * c + 4 * (nb * na) + 4 * (M * M)) (h2' : nb * (2 * Ta) + pb ≤ 2 * SB) (h3 : na * (2 * Tb) + pa ≤ 2 * SA)
    (h4 : A1 + A2 + (W1 - ML * (33 * (a * y + b * x) + K)) + (W2 - MR * (33 * (a * y + b * x) + K)) ≤ pb + pa + 4 * Q) (hM : M = ML + MR)
    (h6 : L * (ML * ML) ≤ 6 * W1) (h7 : L * (MR * MR) ≤ 6 * W2) (h8 : 2 * nb = Tb + h2) (h9 : 2 * na = Ta + e2)
    (hAB : 12 * (e2 * h2) ≤ a * y * (a * y) + b * x * (b * x) + 12 * R) (g1 : b * x * (b * x) ≤ 3 * A1) (g2 : a * y * (a * y) ≤ 3 * A2) :
    10 * (Ta * Tb) + 9 * (W1 + W2) + (b * x * (b * x) + a * y * (a * y)) ≤ 40 * c + 10 * (K * M) + 10 * R := by
  have m1 : 1000000 * (ML * ML) ≤ 6 * W1 := Int.le_trans (Int.mul_le_mul_of_nonneg_right hL (mul_self_nonneg ML)) h6
  have m2 : 1000000 * (MR * MR) ≤ 6 * W2 := Int.le_trans (Int.mul_le_mul_of_nonneg_right hL (mul_self_nonneg MR)) h7
  have m3 := mul_self_nonneg (ML - MR)
  have m4 : 1000000 * (M * M) ≤ 12 * (W1 + W2) := by rw [hM]; grind
  have q1 := mul_self_nonneg (a * y - 198 * M)
  have q2 := mul_self_nonneg (b * x - 198 * M)
  have q3 := mul_self_nonneg M
  have q4 := mul_self_nonneg (b * x)
  have q0 := mul_self_nonneg (a * y)
  have q5 : 12 * (M * (33 * (a * y + b * x))) ≤ a * y * (a * y) + b * x * (b * x) + 78408 * (M * M) := by grind
  have q6 : M * (33 * (a * y + b * x)) + K * M = ML * (33 * (a * y + b * x) + K) + MR * (33 * (a * y + b * x) + K) := by rw [hM]; grind
  have fin : 10 * (e2 * h2) + 10 * (M * (33 * (a * y + b * x))) + 40 * (M * M) + (b * x * (b * x) + a * y * (a * y)) ≤ 10 * A1 + 10 * A2 + (W1 + W2) + 10 * R := by omega
  have r1 : nb * (2 * Ta) = 2 * nb * Ta := by grind
  have r2 : na * (2 * Tb) = 2 * na * Tb := by grind
  have r3 : 4 * (nb * na) = 2 * nb * (2 * na) := by grind
  rw [r1, h8] at h2'
  rw [r2, h9] at h3
  rw [r3, h8, h9] at h1
  have r4 : (Tb + h2) * Ta + (Ta + e2) * Tb - (Tb + h2) * (Ta + e2) = Ta * Tb - e2 * h2 := by grind
  omega

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
theorem NearAny.main_size (h : NearAny L a b D sb sa) (hL : 1000000 ≤ L) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (ha : 1000 ≤ a) (hb : 1000 ≤ b) :
    10 * (tri a (3 * a - m) * tri b (3 * b - n)) + 9 * WW a b D sb sa + (b * excess (ga sa) a * (b * excess (ga sa) a) + a * excess (gb sb) b * (a * excess (gb sb) b)) ≤
      40 * crossings D + 10 * (rest m n a b * MM D sb sa) + 10 * 576 := by
  have hL' : 1000 ≤ L := by omega
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have x := h.up_a hL'
  have y := h.up_b hL'
  have e := sqd_le h.ga_lt hm
  have f := sqd_le (gb_lt sb) hn
  have d0 : 0 ≤ (3 * a - m : Int) ∧ (3 * a - m : Int) ≤ 2 := by omega
  have d1 : 0 ≤ (3 * b - n : Int) ∧ (3 * b - n : Int) ≤ 2 := by omega
  have hR : 12 * ((sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n))) ≤ a * excess (gb sb) b * (a * excess (gb sb) b) + b * excess (ga sa) a * (b * excess (ga sa) a) + 12 * 576 := by
    generalize excess (ga sa) a = X at *
    generalize excess (gb sb) b = Y at *
    generalize (3 * a - m : Int) = d at *
    generalize (3 * b - n : Int) = d' at *
    have t1 : (X + d) * (X + d) ≤ 2 * (X * X) + 8 := by
      have := mul_self_nonneg (X - d)
      have := Int.mul_nonneg (by omega : 0 ≤ 2 - d) (by omega : 0 ≤ 2 + d); grind
    have t2 : (Y + d') * (Y + d') ≤ 2 * (Y * Y) + 8 := by
      have := mul_self_nonneg (Y - d')
      have := Int.mul_nonneg (by omega : 0 ≤ 2 - d') (by omega : 0 ≤ 2 + d'); grind
    have xx := mul_self_nonneg X
    have yy := mul_self_nonneg Y
    have g1 : (sqd (ga sa) a - d) * (sqd (gb sb) b - d') ≤ 3 * (2 * (X * X) + 8) * (3 * (2 * (Y * Y) + 8)) := Int.mul_le_mul (by omega) (by omega) f.1 (by omega)
    have g2 : 100 * Y * (100 * Y) ≤ (b : Int) * b := Int.mul_le_mul y.2 y.2 (by omega) (by omega)
    have g3 := Int.mul_le_mul_of_nonneg_left g2 xx
    have g4 : (1000 : Int) * 1000 ≤ (a : Int) * a := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have g5 := Int.mul_le_mul_of_nonneg_right g4 yy
    have g6 : (1000 : Int) * 1000 ≤ (b : Int) * b := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have g7 := Int.mul_le_mul_of_nonneg_right g6 xx
    have g8 := Int.mul_nonneg xx yy
    grind
  have c1 := collect h.rb h.ra h.obb h.oaa h.oba h.oab
  have c2 := h.combine hm hn hm2 hn2 hL' ha hb
  rw [loss_out_any (OL (gb sb) (ga sa) (off D sb sa)) (fun q p => a * (lf (LB D sb) q + 1) + b * (lf (LA D sa) p + 1)) (lossAny a b sb sa),
    loss_out_any (OR (gb sb) (ga sa) (off D sb sa)) (fun q p => a * (rg (LB D sb) q + 1) + b * (rg (LA D sa) p + 1)) (lossAny a b sb sa)] at c2
  exact final_ineq_size (L := L) (by omega) c1 (h.words_b hm hm2) (h.words_a hn hn2) c2 MM_any (h.weight _ ol_op ob) (h.weight _ or_op ob.rev) (pairs_eq ob (gb_lt sb)) (pairs_eq oa h.ga_lt) hR
    (h.gain_b hL' (by omega)) (h.gain_a hL' (by omega))

theorem mm_nonneg : 0 ≤ MM D sb sa := su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
theorem rest_le (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) : rest m n a b ≤ 18 * (a + b) := by
  have := Int.mul_nonneg (by omega : 0 ≤ (a : Int)) (by omega : 0 ≤ 2 - (3 * b - n : Int))
  have := Int.mul_nonneg (by omega : 0 ≤ (b : Int)) (by omega : 0 ≤ 2 - (3 * a - m : Int))
  unfold rest; grind

/-- **There are few wrong edges.** -/
theorem NearAny.few (h : NearAny L a b D sb sa) (hL : 1000000 ≤ L) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (ha : 1000 ≤ a) (hb : 1000 ≤ b) {k : Nat}
    (h1 : a ≤ k * b) (h2 : b ≤ 2 * a) (hc : 4 * (crossings D : Int) ≤ tri a (3 * a - m) * tri b (3 * b - n)) : MM D sb sa ≤ 200000 * k := by
  have s := h.main_size hL hm hn hm2 hn2 ha hb
  have q1 := mul_self_nonneg ((b : Int) * excess (ga sa) a)
  have q2 := mul_self_nonneg ((a : Int) * excess (gb sb) b)
  have M0 := mm_nonneg (D := D) (sb := sb) (sa := sa)
  have r := Int.mul_le_mul_of_nonneg_right (rest_le hm hn hm2 hn2) M0
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have t1 := type_error ob oa (gb_lt sb) (OL (gb sb) (ga sa) (off D sb sa)) (fun j => pl j 1) (fun q p r => ol_iff r) a b (K := 36 * (a + b)) (by omega)
  have t2 := type_error ob.rev oa.rev (gb_lt sb) (OR (gb sb) (ga sa) (off D sb sa)) (fun j => pl j 1) (fun q p r => or_iff r) a b (K := 36 * (a + b)) (by omega)
  have eM := MM_any (D := D) (sb := sb) (sa := sa)
  unfold WW at s
  generalize MM D sb sa = M at *
  generalize su (eb (OL (gb sb) (ga sa) (off D sb sa))) = M1 at *
  generalize su (eb (OR (gb sb) (ga sa) (off D sb sa))) = M2 at *
  generalize wt a b (OL (gb sb) (ga sa) (off D sb sa)) (LB D sb) (LA D sa) = W1 at *
  generalize wt a b (OR (gb sb) (ga sa) (off D sb sa)) (fun x y => LB D sb y x) (fun x y => LA D sa y x) = W2 at *
  have ab0 : 0 < (a : Int) * b := Int.mul_pos (by omega) (by omega)
  have w : 18 * (W1 + W2) ≤ 360 * ((a + b) * M) + 11520 := by grind
  have key : 9 * ((a : Int) * b) * (720 * ((a + b) * M) - (360 * ((a + b) * M) + 11520)) ≤ 1440 * (36 * (a + b) * (36 * (a + b)) * (36 * (a + b))) := by
    refine Int.le_trans (Int.mul_le_mul_of_nonneg_left (Int.sub_le_sub_left w _) (by omega)) ?_
    rw [eM]; grind
  have g1 : ((a : Int) + b) * (a + b) ≤ 9 * (k * (a * b)) := by
    have := Int.mul_le_mul (by omega : (a : Int) + b ≤ 3 * a) (by omega : (a : Int) + b ≤ 3 * a) (by omega) (by omega)
    have h1' : (a : Int) ≤ k * b := by exact_mod_cast h1
    have := Int.mul_le_mul_of_nonneg_left h1' (by omega : 0 ≤ (a : Int))
    grind
  have g2 := Int.mul_le_mul_of_nonneg_left g1 (by omega : 0 ≤ 1440 * 46656 * ((a : Int) + b))
  have g3 := Int.mul_le_mul_of_nonneg_left (by omega : (103680 : Int) ≤ 52 * (a + b)) (by omega : 0 ≤ (a : Int) * b)
  have k1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with e | e
    · subst e; omega
    · exact e
  have g4 := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ k) (Int.mul_nonneg (by omega : 0 ≤ (a : Int) * b) (by omega : 0 ≤ (a : Int) + b))
  have pos : 0 < (a : Int) * b * (a + b) := Int.mul_pos ab0 (by omega)
  refine Int.le_of_mul_le_mul_left (a := (a : Int) * b * (a + b)) ?_ pos
  grind

/-- **No group is too large.** -/
theorem NearAny.no_excess (h : NearAny L a b D sb sa) (hL : 1000000 ≤ L) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) {k : Nat}
    (ha : 1000000000 * (k * k) ≤ a) (hb : 1000000000 * (k * k) ≤ b) (h1 : a ≤ k * b) (h2 : b ≤ 2 * a) (hk : 1 ≤ k) (hc : 4 * (crossings D : Int) ≤ tri a (3 * a - m) * tri b (3 * b - n)) :
    excess (ga sa) a = 0 ∧ excess (gb sb) b = 0 := by
  have kk : 1 ≤ k * k := Nat.mul_pos hk hk
  have few := h.few hL hm hn hm2 hn2 (by omega) (by omega) h1 h2 hc
  have s := h.main_size hL hm hn hm2 hn2 (by omega) (by omega)
  have M0 := mm_nonneg (D := D) (sb := sb) (sa := sa)
  have r := Int.mul_le_mul_of_nonneg_right (rest_le hm hn hm2 hn2) M0
  have r2 := Int.mul_le_mul_of_nonneg_left few (by omega : 0 ≤ 18 * ((a : Int) + b))
  have W0 : 0 ≤ WW a b D sb sa := by
    have h1 := wt_ge (Rb := LB D sb) (Ra := LA D sa) a b (OL (gb sb) (ga sa) (off D sb sa))
    have h2 := wt_ge (Rb := fun x y => LB D sb y x) (Ra := fun x y => LA D sa y x) a b (OR (gb sb) (ga sa) (off D sb sa))
    have h3 := Int.mul_nonneg (by omega : 0 ≤ (b : Int)) M0
    rw [MM_any, Int.mul_add] at h3
    unfold WW; omega
  have x0 := excess_nonneg (ga sa) a
  have y0 := excess_nonneg (gb sb) b
  have q1 := mul_self_nonneg ((b : Int) * excess (ga sa) a)
  have q2 := mul_self_nonneg ((a : Int) * excess (gb sb) b)
  have h1' : (a : Int) ≤ k * b := by exact_mod_cast h1
  have ha' : 1000000000 * ((k : Int) * k) ≤ a := by have e := Int.natCast_mul k k; omega
  have hb' : 1000000000 * ((k : Int) * k) ≤ b := by have e := Int.natCast_mul k k; omega
  have kk' : (1 : Int) ≤ k * k := by exact_mod_cast kk
  have kk2 : (k : Int) ≤ k * k := by exact_mod_cast Nat.le_mul_of_pos_left k hk
  generalize excess (ga sa) a = X at *
  generalize excess (gb sb) b = Y at *
  constructor
  · rcases (by omega : X = 0 ∨ 1 ≤ X) with e | e
    · exact e
    · exfalso
      have e1 : (b : Int) ≤ b * X := by have := Int.mul_le_mul_of_nonneg_left e (by omega : 0 ≤ (b : Int)); omega
      have e2 := Int.mul_le_mul e1 e1 (by omega) (by omega)
      have e3 := Int.mul_le_mul_of_nonneg_left hb' (by omega : 0 ≤ (b : Int))
      have e4 := Int.mul_le_mul_of_nonneg_left h1' (by omega : 0 ≤ (k : Int))
      have e5 := Int.mul_le_mul_of_nonneg_left kk2 (by omega : 0 ≤ (b : Int))
      have e6 := Int.mul_le_mul_of_nonneg_left kk' (by omega : 0 ≤ (b : Int))
      grind
  · rcases (by omega : Y = 0 ∨ 1 ≤ Y) with e | e
    · exact e
    · exfalso
      have e1 : (a : Int) ≤ a * Y := by have := Int.mul_le_mul_of_nonneg_left e (by omega : 0 ≤ (a : Int)); omega
      have e2 := Int.mul_le_mul e1 e1 (by omega) (by omega)
      have e3 := Int.mul_le_mul_of_nonneg_left ha' (by omega : 0 ≤ (a : Int))
      have e5 := Int.mul_le_mul_of_nonneg_left kk2 (by omega : 0 ≤ (a : Int))
      have e6 := Int.mul_le_mul_of_nonneg_left kk' (by omega : 0 ≤ (a : Int))
      have e7 := Int.mul_le_mul_of_nonneg_left (by omega : (b : Int) ≤ 2 * a) (by omega : 0 ≤ (k : Int))
      grind
end
end BookCrossing.Stable
