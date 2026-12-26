import BookCrossing.Stable.Combine
/-!
# Drawings close to the normal drawing have at least as many crossings as the construction
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-! ## The words of the pairs -/
theorem wB_one : ∀ (j i g g' : Fin 3), bi (Nat.beq (wB j.val i.val g.val g'.val) 1) = bi (Nat.beq i.val j.val && Nat.beq g.val 1) + bi (Nat.beq i.val (pl j.val 1)) + bi (Nat.beq i.val (pl j.val 2) && Nat.beq g'.val 2) := by decide +kernel
theorem wA_two : ∀ (i j g g' : Fin 3), bi (Nat.beq (wA i.val j.val g.val g'.val) 2) = bi (Nat.beq j.val i.val && Nat.beq g'.val 2) + bi (Nat.beq j.val (pl i.val 2)) + bi (Nat.beq j.val (pl i.val 1) && Nat.beq g.val 1) := by decide +kernel

/-- sums over the pairs of all groups -/
theorem Ord.pairs {n : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool} (h : Ord J R) (hJ : ∀ w, J w < 3) (F : Nat → Int) :
    2 * (su fun v => su fun w => bi (R v w) * F (J v)) = gs J 0 * ((gs J 0 - 1) * F 0) + gs J 1 * ((gs J 1 - 1) * F 1) + gs J 2 * ((gs J 2 - 1) * F 2) := by
  rw [← sum_groups hJ fun j => (gs J j - 1) * F j]
  have e1 : (su fun v => su fun w => bi (R v w) * F (J v)) = su fun v => rg R v * F (J v) := su_congr fun v => su_smul' _ _
  have e2 : (su fun v => su fun w => bi (R v w) * F (J v)) = su fun v => lf R v * F (J v) := by
    rw [su_congr fun v => su_congr fun w => bi_mul_congr (y := F (J w)) fun r => by rw [h.grp v w r], su_comm fun v w => bi (R v w) * F (J w)]
    exact su_congr fun v => su_smul' _ _
  have e3 : (su fun v => lf R v * F (J v)) + (su fun v => rg R v * F (J v)) = su fun v => (gs J (J v) - 1) * F (J v) := by
    rw [← su_add]
    exact su_congr fun v => by rw [← Int.add_mul]; have := h.size v; congr 1; omega
  omega

section
variable {L a b : Nat} {D : BookDrawing (3 * a) (3 * b) 3} {sb : Fin (3 * b) → Nat} {sa : Fin (3 * a) → Nat}
theorem Near.words_b (h : Near L a b D sb sa) :
    NB D sb * (6 * ((a : Int) * a) - 6 * a) + DB D sb sa ≤ 2 * su fun v => su fun w => bi (LB D sb v w) * su fun s => su fun t => CB D sb sa v w s t := by
  unfold NB DB
  rw [← su_smul', ← su_add, ← su_smul]
  refine su_le fun v => ?_
  rw [← su_smul', ← su_add, ← su_smul]
  refine su_le fun w => ?_
  rw [← Int.mul_add, Int.mul_left_comm 2 (bi (LB D sb v w))]
  refine bi_mul_le fun r => ?_
  have g := (ord_b h.rb).grp v w r
  have e : gs (WB D sb sa v w) 1 = rho (gb sb) (ga sa) (off D sb sa) v + gs (ga sa) (pl (gb sb v) 1) + lam (gb sb) (ga sa) (off D sb sa) w := by
    unfold gs rho lam
    rw [← su_add, ← su_add, ← g]
    exact su_congr fun s => wB_one ⟨gb sb v, gb_lt sb v⟩ ⟨ga sa s, h.ga_lt s⟩ ⟨off D sb sa v s, off_lt D sb sa v s⟩ ⟨off D sb sa w s, off_lt D sb sa w s⟩
  have k := word_sum (a := a) (Int.natCast_mul 3 a) (WB D sb sa v w) (fun s => pl_lt _ _) (by decide : 1 < 3)
  rw [e] at k
  unfold ex
  have e2 : rho (gb sb) (ga sa) (off D sb sa) v + gs (ga sa) (pl (gb sb v) 1) + lam (gb sb) (ga sa) (off D sb sa) w - a =
    gs (ga sa) (pl (gb sb v) 1) - a + rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w := by omega
  rw [e2] at k
  exact k
theorem Near.words_a (h : Near L a b D sb sa) :
    NA D sa * (6 * ((b : Int) * b) - 6 * b) + DA D sb sa ≤ 2 * su fun s => su fun t => bi (LA D sa s t) * su fun v => su fun w => CA D sb sa v w s t := by
  unfold NA DA
  rw [← su_smul', ← su_add, ← su_smul]
  refine su_le fun s => ?_
  rw [← su_smul', ← su_add, ← su_smul]
  refine su_le fun t => ?_
  rw [← Int.mul_add, Int.mul_left_comm 2 (bi (LA D sa s t))]
  refine bi_mul_le fun r => ?_
  have g := (ord_a h.ra).grp s t r
  have e : gs (WA D sb sa s t) 2 = sig (gb sb) (ga sa) (off D sb sa) t + gs (gb sb) (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s := by
    unfold gs sig mu
    rw [← su_add, ← su_add, ← g]
    exact su_congr fun v => wA_two ⟨ga sa s, h.ga_lt s⟩ ⟨gb sb v, gb_lt sb v⟩ ⟨off D sb sa v s, off_lt D sb sa v s⟩ ⟨off D sb sa v t, off_lt D sb sa v t⟩
  have k := word_sum (a := b) (Int.natCast_mul 3 b) (WA D sb sa s t) (fun s => pl_lt _ _) (by decide : 2 < 3)
  rw [e] at k
  unfold hx
  have e2 : sig (gb sb) (ga sa) (off D sb sa) t + gs (gb sb) (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s - b =
    gs (gb sb) (pl (ga sa s) 2) - b + mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t := by omega
  rw [e2] at k
  exact k

/-! ## Pairs in the same group -/
theorem group_square {g b : Int} (hb : 100 ≤ b) (h : 999 * b ≤ 1000 * g) : 2 * (b * b) ≤ 3 * (g * (g - 1)) := by
  have h1 : 0 ≤ (1000 * g - 999 * b) * b := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (1000 * g - 999 * b) * g := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (b - 100) * b := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (g - 50) * g := Int.mul_nonneg (by omega) (by omega)
  grind
theorem weigh {g b x : Int} (hx : 0 ≤ x) (h : 2 * (b * b) ≤ 3 * (g * (g - 1))) : 2 * (b * b * x) ≤ g * ((g - 1) * (3 * x)) := by
  have := Int.mul_le_mul_of_nonneg_right h hx
  grind
theorem Near.gain_b (h : Near L a b D sb sa) (hL : 1000 ≤ L) (hb : 100 ≤ b) :
    (b : Int) * xi a sa * (b * xi a sa) ≤ 3 * su fun v => su fun w => bi (LB D sb v w) * (3 * (pos (ex a sa (pl (gb sb v) 1)) * pos (ex a sa (pl (gb sb v) 1)))) := by
  have k := (ord_b (D := D) h.rb).pairs (gb_lt sb) fun j => 3 * (pos (ex a sa (pl j 1)) * pos (ex a sa (pl j 1)))
  have g := fun j (hj : j < 3) => weigh (mul_self_nonneg (pos (ex a sa (pl j 1)))) (group_square (by omega : (100 : Int) ≤ b) (h.sb_int hL hj).1)
  have g0 := g 0 (by decide)
  have g1 := g 1 (by decide)
  have g2 := g 2 (by decide)
  have e0 : pl 0 1 = 1 := rfl
  have e1 : pl 1 1 = 2 := rfl
  have e2 : pl 2 1 = 0 := rfl
  rw [e0] at g0
  rw [e1] at g1
  rw [e2] at g2
  simp only [e0, e1, e2] at k
  have s := Int.mul_le_mul_of_nonneg_left (sq3 (pos (ex a sa 0)) (pos (ex a sa 1)) (pos (ex a sa 2))) (mul_self_nonneg (b : Int))
  unfold xi
  grind
theorem Near.gain_a (h : Near L a b D sb sa) (hL : 1000 ≤ L) (ha : 100 ≤ a) :
    (a : Int) * eta b sb * (a * eta b sb) ≤ 3 * su fun s => su fun t => bi (LA D sa s t) * (3 * (pos (hx b sb (pl (ga sa s) 2)) * pos (hx b sb (pl (ga sa s) 2)))) := by
  have k := (ord_a (D := D) h.ra).pairs h.ga_lt fun j => 3 * (pos (hx b sb (pl j 2)) * pos (hx b sb (pl j 2)))
  have g := fun j (hj : j < 3) => weigh (mul_self_nonneg (pos (hx b sb (pl j 2)))) (group_square (by omega : (100 : Int) ≤ a) (h.sa_int hL hj).1)
  have g0 := g 0 (by decide)
  have g1 := g 1 (by decide)
  have g2 := g 2 (by decide)
  have e0 : pl 0 2 = 2 := rfl
  have e1 : pl 1 2 = 0 := rfl
  have e2 : pl 2 2 = 1 := rfl
  rw [e0] at g0
  rw [e1] at g1
  rw [e2] at g2
  simp only [e0, e1, e2] at k
  have s := Int.mul_le_mul_of_nonneg_left (sq3 (pos (hx b sb 0)) (pos (hx b sb 1)) (pos (hx b sb 2))) (mul_self_nonneg (a : Int))
  unfold eta
  grind

/-- number of pairs of vertices in the same group -/
theorem Near.nb_eq (h : Near L a b D sb sa) : 2 * NB D sb = 3 * ((b : Int) * b) - 3 * b + (hx b sb 0 * hx b sb 0 + hx b sb 1 * hx b sb 1 + hx b sb 2 * hx b sb 2) := by
  have k := (ord_b (D := D) h.rb).pairs (gb_lt sb) fun _ => 1
  rw [su_congr fun v => su_congr fun w => Int.mul_one (bi (LB D sb v w))] at k
  have s := size_sum (gb_lt sb)
  show 2 * (su fun v => su fun w => bi (LB D sb v w)) = _
  rw [k]
  unfold hx
  have e : gs (gb sb) 0 = 3 * b - gs (gb sb) 1 - gs (gb sb) 2 := by omega
  rw [e]; grind
theorem Near.na_eq (h : Near L a b D sb sa) : 2 * NA D sa = 3 * ((a : Int) * a) - 3 * a + (ex a sa 0 * ex a sa 0 + ex a sa 1 * ex a sa 1 + ex a sa 2 * ex a sa 2) := by
  have k := (ord_a (D := D) h.ra).pairs h.ga_lt fun _ => 1
  rw [su_congr fun v => su_congr fun w => Int.mul_one (bi (LA D sa v w))] at k
  have s := size_sum h.ga_lt
  show 2 * (su fun v => su fun w => bi (LA D sa v w)) = _
  rw [k]
  unfold ex
  have e : gs (ga sa) 0 = 3 * a - gs (ga sa) 1 - gs (ga sa) 2 := by omega
  rw [e]; grind
theorem sq_le {x y : Int} (h : -y ≤ x ∧ x ≤ y) : x * x ≤ y * y := by
  have h1 : 0 ≤ (y - x) * (y + x) := Int.mul_nonneg (by omega) (by omega)
  grind

/-! ## The number of wrong edges between opposite groups -/
theorem MM_eq : MM D sb sa = su (eb (OL (gb sb) (ga sa) (off D sb sa))) + su (eb (OR (gb sb) (ga sa) (off D sb sa))) := by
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
/-- the weight of the wrong edges -/
def WL (D : BookDrawing (3 * a) (3 * b) 3) (sb : Fin (3 * b) → Nat) (sa : Fin (3 * a) → Nat) : Int :=
  su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * (a * (lf (LB D sb) q + 1) + b * (lf (LA D sa) p + 1))
def WR (D : BookDrawing (3 * a) (3 * b) 3) (sb : Fin (3 * b) → Nat) (sa : Fin (3 * a) → Nat) : Int :=
  su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * (a * (rg (LB D sb) q + 1) + b * (rg (LA D sa) p + 1))
/-- `O` is one of the two types of wrong edges -/
theorem Near.weight (h : Near L a b D sb sa) (O : Fin (3 * b) → Fin (3 * a) → Bool) (hO : ∀ q p, O q p = true → OP D sb sa q p = true) {R : Fin (3 * b) → Fin (3 * b) → Bool} (hR : Ord (gb sb) R)
    (z : Fin (3 * a) → Int) (hz : ∀ p, 0 ≤ z p) : (L : Int) * (su (eb O) * su (eb O)) ≤ 6 * su fun q => su fun p => bi (O q p) * (a * (lf R q + 1) + b * (z p + 1)) := by
  refine Int.le_trans (hR.weight (gb_lt sb) (eb O) (eb_nonneg O) (by omega) fun q => Int.le_trans (Int.mul_le_mul_of_nonneg_left (su_le fun p => bi_le fun r => hO q p r) (by omega)) (h.opp_b q)) ?_
  refine Int.mul_le_mul_of_nonneg_left (su_le fun q => ?_) (by omega)
  unfold eb
  rw [← su_smul']
  refine su_le fun p => bi_mul_le fun _ => ?_
  have := Int.mul_nonneg (by omega : 0 ≤ (b : Int)) (by have := hz p; omega : 0 ≤ z p + 1)
  omega
theorem Near.weight_L (h : Near L a b D sb sa) : (L : Int) * (su (eb (OL (gb sb) (ga sa) (off D sb sa))) * su (eb (OL (gb sb) (ga sa) (off D sb sa)))) ≤ 6 * WL D sb sa :=
  h.weight _ (fun q p r => by
    unfold OL at r; unfold OP
    rw [Bool.and_eq_true, beq_iff] at r ⊢
    exact ⟨r.1, by rw [beq_iff.1 r.2]; rfl⟩) (ord_b h.rb) (lf (LA D sa)) fun p => lf_nonneg p
theorem Near.weight_R (h : Near L a b D sb sa) : (L : Int) * (su (eb (OR (gb sb) (ga sa) (off D sb sa))) * su (eb (OR (gb sb) (ga sa) (off D sb sa)))) ≤ 6 * WR D sb sa :=
  h.weight _ (fun q p r => by
    unfold OR at r; unfold OP
    rw [Bool.and_eq_true, beq_iff] at r ⊢
    exact ⟨r.1, by rw [beq_iff.1 r.2]; rfl⟩) (ord_b h.rb).rev (rg (LA D sa)) fun p => rg_nonneg p
theorem loss_out (O : Fin (3 * b) → Fin (3 * a) → Bool) (T : Fin (3 * b) → Fin (3 * a) → Int) (c : Int) : (su fun q => su fun p => bi (O q p) * (T q p - c)) = (su fun q => su fun p => bi (O q p) * T q p) - su (eb O) * c := by
  unfold eb
  rw [← su_smul', ← su_sub]
  refine su_congr fun q => ?_
  rw [← su_smul', ← su_sub]
  exact su_congr fun p => Int.mul_sub _ _ _
end

/-- the numbers at the end -/
theorem final_ineq {a b L c nb na db da SB SA Q M ML MR W1 W2 A1 A2 e2 h2 x y : Int} (hL : 100000 ≤ L) (hx0 : 0 ≤ x) (hxa : 100 * x ≤ a)
    (h1 : 2 * SB + 2 * SA + 4 * Q ≤ 4 * c + 4 * (nb * na) + 4 * (M * M)) (h2' : nb * (6 * (a * a) - 6 * a) + db ≤ 2 * SB) (h3 : na * (6 * (b * b) - 6 * b) + da ≤ 2 * SA)
    (h4 : A1 + A2 + (W1 - ML * (33 * (a * y + b * x))) + (W2 - MR * (33 * (a * y + b * x))) ≤ db + da + 4 * Q) (hM : M = ML + MR)
    (h6 : L * (ML * ML) ≤ 6 * W1) (h7 : L * (MR * MR) ≤ 6 * W2) (h8 : 2 * nb = 3 * (b * b) - 3 * b + h2) (h9 : 2 * na = 3 * (a * a) - 3 * a + e2)
    (he : 0 ≤ e2 ∧ e2 ≤ 3 * (x * x)) (hh : 0 ≤ h2 ∧ h2 ≤ 3 * (y * y)) (g1 : b * x * (b * x) ≤ 3 * A1) (g2 : a * y * (a * y) ≤ 3 * A2) :
    (3 * (a * a) - 3 * a) * (3 * (b * b) - 3 * b) ≤ 4 * c := by
  -- few wrong edges
  have m1 : 100000 * (ML * ML) ≤ 6 * W1 := Int.le_trans (Int.mul_le_mul_of_nonneg_right hL (mul_self_nonneg ML)) h6
  have m2 : 100000 * (MR * MR) ≤ 6 * W2 := Int.le_trans (Int.mul_le_mul_of_nonneg_right hL (mul_self_nonneg MR)) h7
  have m3 := mul_self_nonneg (ML - MR)
  have m4 : 100000 * (M * M) ≤ 12 * (W1 + W2) := by rw [hM]; grind
  -- the product of the two deviations
  have p1 : e2 * h2 ≤ 3 * (x * x) * (3 * (y * y)) := Int.mul_le_mul he.2 hh.2 hh.1 (Int.le_trans he.1 he.2)
  have p2 : 0 ≤ (a - 100 * x) * (a + 100 * x) := Int.mul_nonneg (by omega) (by omega)
  have p3 := Int.mul_nonneg p2 (mul_self_nonneg y)
  have p4 : 12 * (e2 * h2) ≤ a * y * (a * y) := by
    have p5 := Int.mul_nonneg (mul_self_nonneg x) (mul_self_nonneg y)
    grind
  -- the loss
  have q1 := mul_self_nonneg (a * y - 198 * M)
  have q2 := mul_self_nonneg (b * x - 198 * M)
  have q3 := mul_self_nonneg M
  have q4 := mul_self_nonneg (b * x)
  have q0 := mul_self_nonneg (a * y)
  have q5 : 12 * (M * (33 * (a * y + b * x))) ≤ a * y * (a * y) + b * x * (b * x) + 78408 * (M * M) := by grind
  have q6 : M * (33 * (a * y + b * x)) = ML * (33 * (a * y + b * x)) + MR * (33 * (a * y + b * x)) := by rw [hM, Int.add_mul]
  have fin : e2 * h2 + M * (33 * (a * y + b * x)) + 4 * (M * M) ≤ A1 + A2 + W1 + W2 := by omega
  -- the main terms
  have r1 : nb * (6 * (a * a) - 6 * a) = 2 * nb * (3 * (a * a) - 3 * a) := by grind
  have r2 : na * (6 * (b * b) - 6 * b) = 2 * na * (3 * (b * b) - 3 * b) := by grind
  have r3 : 4 * (nb * na) = 2 * nb * (2 * na) := by grind
  rw [r1, h8] at h2'
  rw [r2, h9] at h3
  rw [r3, h8, h9] at h1
  generalize 3 * (a * a) - 3 * a = Ta at *
  generalize 3 * (b * b) - 3 * b = Tb at *
  have r4 : (Tb + h2) * Ta + (Ta + e2) * Tb - (Tb + h2) * (Ta + e2) = Ta * Tb - e2 * h2 := by grind
  omega

/-- the first factor in the number of crossings of the construction -/
theorem floor_le {a x : Nat} (ha : 1 ≤ a) (hx : x = (3 * a - 1) * (3 * a - 2) / 6) : 2 * (x : Int) ≤ 3 * ((a : Int) * a) - 3 * a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
  have h1 : 6 * x ≤ (3 * (1 + d) - 1) * (3 * (1 + d) - 2) := by rw [hx]; exact Nat.mul_div_le _ _
  rw [(by omega : 3 * (1 + d) - 1 = 3 * d + 2), (by omega : 3 * (1 + d) - 2 = 3 * d + 1)] at h1
  have h2 : (6 * x : Int) ≤ (3 * d + 2) * (3 * d + 1) := by exact_mod_cast h1
  have h3 : ((3 * d + 2) * (3 * d + 1) : Int) = 9 * (d * d) + 9 * d + 2 := by grind
  have h4 : 3 * (((1 + d : Nat) : Int) * (1 + d : Nat)) - 3 * (1 + d : Nat) = 3 * (d * d : Int) + 3 * d := by
    rw [Int.natCast_add]; grind
  omega

/-- **Main theorem of this part.** A drawing that is close to the normal drawing has at least as many crossings as the construction. -/
theorem lower_bound_near : ∃ L N : Nat, ∀ a b : Nat, N ≤ a → N ≤ b → ∀ (D : BookDrawing (3 * a) (3 * b) 3) (sb : Fin (3 * b) → Nat) (sa : Fin (3 * a) → Nat),
    Near L a b D sb sa → (3 * a - 1) * (3 * a - 2) / 6 * ((3 * b - 1) * (3 * b - 2) / 6) ≤ crossings D := by
  refine ⟨100000, 100, fun a b ha hb D sb sa h => ?_⟩
  have hL : 1000 ≤ 100000 := by decide
  have c1 := collect h.rb h.ra h.obb h.oaa h.oba h.oab
  have c2 := h.combine hL ha hb
  rw [loss_out (OL (gb sb) (ga sa) (off D sb sa)) (fun q p => a * (lf (LB D sb) q + 1) + b * (lf (LA D sa) p + 1)) (loss a b sb sa),
    loss_out (OR (gb sb) (ga sa) (off D sb sa)) (fun q p => a * (rg (LB D sb) q + 1) + b * (rg (LA D sa) p + 1)) (loss a b sb sa)] at c2
  have x := h.xi_small hL
  have e := fun i (hi : i < 3) => sq_le (h.ex_le hi)
  have f := fun i (hi : i < 3) => sq_le (hx_le (b := b) (sb := sb) hi)
  have e0 := e 0 (by decide)
  have e1 := e 1 (by decide)
  have e2 := e 2 (by decide)
  have f0 := f 0 (by decide)
  have f1 := f 1 (by decide)
  have f2 := f 2 (by decide)
  have key := final_ineq (Int.le_refl 100000) x.1 x.2 c1 h.words_b h.words_a c2 MM_eq h.weight_L h.weight_R h.nb_eq h.na_eq
    ⟨by have := mul_self_nonneg (ex a sa 0); have := mul_self_nonneg (ex a sa 1); have := mul_self_nonneg (ex a sa 2); omega, by omega⟩
    ⟨by have := mul_self_nonneg (hx b sb 0); have := mul_self_nonneg (hx b sb 1); have := mul_self_nonneg (hx b sb 2); omega, by omega⟩ (h.gain_b hL hb) (h.gain_a hL ha)
  have u := floor_le (by omega : 1 ≤ a) rfl
  have v := floor_le (by omega : 1 ≤ b) rfl
  generalize (3 * a - 1) * (3 * a - 2) / 6 = X at u ⊢
  generalize (3 * b - 1) * (3 * b - 2) / 6 = Y at v ⊢
  have w := Int.mul_le_mul u v (by omega) (Int.le_trans (by omega) u)
  have w2 : (2 * X * (2 * Y) : Int) = 4 * (X * Y) := by grind
  have w3 : (X * Y : Int) ≤ crossings D := by omega
  exact_mod_cast w3
end BookCrossing.Stable
