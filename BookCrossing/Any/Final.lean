import BookCrossing.Any.Lower
/-!
# The lower bounds for drawings close to the normal drawing, for all `m` and `n`
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- the numbers at the end -/
theorem final_ineq_any {a b L c nb na pb pa SB SA Q M ML MR W1 W2 A1 A2 e2 h2 x y Ta Tb K R : Int} (hL : 1000000 ≤ L)
    (h1 : 2 * SB + 2 * SA + 4 * Q ≤ 4 * c + 4 * (nb * na) + 4 * (M * M)) (h2' : nb * (2 * Ta) + pb ≤ 2 * SB) (h3 : na * (2 * Tb) + pa ≤ 2 * SA)
    (h4 : A1 + A2 + (W1 - ML * (33 * (a * y + b * x) + K)) + (W2 - MR * (33 * (a * y + b * x) + K)) ≤ pb + pa + 4 * Q) (hM : M = ML + MR)
    (h6 : L * (ML * ML) ≤ 6 * W1) (h7 : L * (MR * MR) ≤ 6 * W2) (h8 : 2 * nb = Tb + h2) (h9 : 2 * na = Ta + e2)
    (hAB : 12 * (e2 * h2) ≤ a * y * (a * y) + b * x * (b * x) + 12 * R) (g1 : b * x * (b * x) ≤ 3 * A1) (g2 : a * y * (a * y) ≤ 3 * A2) :
    10 * (Ta * Tb) + 9 * (W1 + W2) ≤ 40 * c + 10 * (K * M) + 10 * R := by
  -- few wrong edges
  have m1 : 1000000 * (ML * ML) ≤ 6 * W1 := Int.le_trans (Int.mul_le_mul_of_nonneg_right hL (mul_self_nonneg ML)) h6
  have m2 : 1000000 * (MR * MR) ≤ 6 * W2 := Int.le_trans (Int.mul_le_mul_of_nonneg_right hL (mul_self_nonneg MR)) h7
  have m3 := mul_self_nonneg (ML - MR)
  have m4 : 1000000 * (M * M) ≤ 12 * (W1 + W2) := by rw [hM]; grind
  -- the loss
  have q1 := mul_self_nonneg (a * y - 198 * M)
  have q2 := mul_self_nonneg (b * x - 198 * M)
  have q3 := mul_self_nonneg M
  have q4 := mul_self_nonneg (b * x)
  have q0 := mul_self_nonneg (a * y)
  have q5 : 12 * (M * (33 * (a * y + b * x))) ≤ a * y * (a * y) + b * x * (b * x) + 78408 * (M * M) := by grind
  have q6 : M * (33 * (a * y + b * x)) + K * M = ML * (33 * (a * y + b * x) + K) + MR * (33 * (a * y + b * x) + K) := by rw [hM]; grind
  have fin : 10 * (e2 * h2) + 10 * (M * (33 * (a * y + b * x))) + 40 * (M * M) ≤ 10 * A1 + 10 * A2 + (W1 + W2) + 10 * R := by omega
  -- the main terms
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
theorem MM_any : MM D sb sa = su (eb (OL (gb sb) (ga sa) (off D sb sa))) + su (eb (OR (gb sb) (ga sa) (off D sb sa))) := by
  unfold MM eb
  rw [← su_add]
  refine su_congr fun v => ?_
  rw [← su_add]
  refine su_congr fun s => ?_
  unfold OP OL OR
  rw [bi_and, bi_and, bi_and, ← Int.mul_add]
  congr 1
  have := off_lt D sb sa v s
  rcases (by omega : off D sb sa v s = 0 ∨ off D sb sa v s = 1 ∨ off D sb sa v s = 2) with e | e | e <;> rw [e] <;> rfl
/-- the weight of the wrong edges of one type -/
def wt {n m : Nat} (a b : Nat) (O : Fin n → Fin m → Bool) (Rb : Fin n → Fin n → Bool) (Ra : Fin m → Fin m → Bool) : Int :=
  su fun q => su fun p => bi (O q p) * (a * (lf Rb q + 1) + b * (lf Ra p + 1))
theorem NearAny.weight (h : NearAny L a b D sb sa) (O : Fin n → Fin m → Bool) (hO : ∀ q p, O q p = true → OP D sb sa q p = true) {Rb : Fin n → Fin n → Bool} {Ra : Fin m → Fin m → Bool} (hR : Ord (gb sb) Rb) :
    (L : Int) * (su (eb O) * su (eb O)) ≤ 6 * wt a b O Rb Ra := by
  refine Int.le_trans (hR.weight (gb_lt sb) (eb O) (eb_nonneg O) (by omega) fun q => Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun p => bi_le fun r => hO q p r) (by omega)) (h.opp_b q)) ?_
  refine Int.mul_le_mul_of_nonneg_left (su_le fun q => ?_) (by omega)
  unfold eb
  rw [← su_smul']
  refine su_le fun p => bi_mul_le fun _ => ?_
  have := Int.mul_nonneg (by omega : 0 ≤ (b : Int)) (by have := lf_nonneg (R := Ra) p; omega : 0 ≤ lf Ra p + 1)
  omega
theorem ol_op (q : Fin n) (p : Fin m) (r : OL (gb sb) (ga sa) (off D sb sa) q p = true) : OP D sb sa q p = true := by
  unfold OL at r; unfold OP
  rw [Bool.and_eq_true, beq_iff] at r ⊢
  exact ⟨r.1, by rw [beq_iff.1 r.2]; rfl⟩
theorem or_op (q : Fin n) (p : Fin m) (r : OR (gb sb) (ga sa) (off D sb sa) q p = true) : OP D sb sa q p = true := by
  unfold OR at r; unfold OP
  rw [Bool.and_eq_true, beq_iff] at r ⊢
  exact ⟨r.1, by rw [beq_iff.1 r.2]; rfl⟩
theorem loss_out_any (O : Fin n → Fin m → Bool) (T : Fin n → Fin m → Int) (c : Int) : (su fun q => su fun p => bi (O q p) * (T q p - c)) = (su fun q => su fun p => bi (O q p) * T q p) - su (eb O) * c := by
  unfold eb
  rw [← su_smul', ← su_sub]
  refine su_congr fun q => ?_
  rw [← su_smul', ← su_sub]
  exact su_congr fun p => Int.mul_sub _ _ _

/-- the weight of all wrong edges between opposite groups -/
def WW (a b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Int :=
  wt a b (OL (gb sb) (ga sa) (off D sb sa)) (LB D sb) (LA D sa) + wt a b (OR (gb sb) (ga sa) (off D sb sa)) (fun x y => LB D sb y x) (fun x y => LA D sa y x)
/-- the loss for one edge because `m` and `n` need not be divisible by 3 -/
def rest (m n a b : Nat) : Int := 9 * ((a : Int) * (3 * b - n) + b * (3 * a - m))

/-- **The main inequality.** -/
theorem NearAny.main (h : NearAny L a b D sb sa) (hL : 1000000 ≤ L) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (ha : 1000 ≤ a) (hb : 1000 ≤ b) {R : Int}
    (hR : 12 * ((sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n))) ≤ a * excess (gb sb) b * (a * excess (gb sb) b) + b * excess (ga sa) a * (b * excess (ga sa) a) + 12 * R) :
    10 * (tri a (3 * a - m) * tri b (3 * b - n)) + 9 * WW a b D sb sa ≤ 40 * crossings D + 10 * (rest m n a b * MM D sb sa) + 10 * R := by
  have hL' : 1000 ≤ L := by omega
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have c1 := collect h.rb h.ra h.obb h.oaa h.oba h.oab
  have c2 := h.combine hm hn hm2 hn2 hL' ha hb
  rw [loss_out_any (OL (gb sb) (ga sa) (off D sb sa)) (fun q p => a * (lf (LB D sb) q + 1) + b * (lf (LA D sa) p + 1)) (lossAny a b sb sa),
    loss_out_any (OR (gb sb) (ga sa) (off D sb sa)) (fun q p => a * (rg (LB D sb) q + 1) + b * (rg (LA D sa) p + 1)) (lossAny a b sb sa)] at c2
  exact final_ineq_any (L := L) (by omega) c1 (h.words_b hm hm2) (h.words_a hn hn2) c2 MM_any (h.weight _ ol_op ob) (h.weight _ or_op ob.rev) (pairs_eq ob (gb_lt sb)) (pairs_eq oa h.ga_lt) hR
    (h.gain_b hL' (by omega)) (h.gain_a hL' (by omega))
end
end BookCrossing.Stable
