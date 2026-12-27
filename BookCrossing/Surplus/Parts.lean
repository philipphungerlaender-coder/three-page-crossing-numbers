import BookCrossing.Surplus.Word
/-!
# The parts of the formula for the number of crossings

`Close.parts`: the number of crossings in terms of the two sides (`gL`, `gR`) and of `surplus`. The mirror image exchanges the two sides.
`surplus` is split according to the groups: `SXB`, `SXA` are the costs of the words of all pairs in one group, and `SQR`, `SQL` belong to two neighbouring groups.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem by_group {n : Nat} {J : Fin n → Nat} (hJ : ∀ w, J w < 3) (F : Fin n → Int) :
    su F = (su fun v => bi (Nat.beq (J v) 0) * F v) + (su fun v => bi (Nat.beq (J v) 1) * F v) + su fun v => bi (Nat.beq (J v) 2) * F v := by
  rw [← su_add, ← su_add]
  refine su_congr fun v => ?_
  rw [← Int.add_mul, ← Int.add_mul, three_groups (hJ v), Int.one_mul]

section
variable {m n : Nat} (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat)
/-- the costs of the words of all pairs in the group `B_j`, and in `A_i` -/
def SXB (a j : Nat) : Int := su fun v => su fun w => bi (LB D sb v w) * (bi (Nat.beq (gb sb v) j) * XB D sb sa a v w)
def SXA (b i : Nat) : Int := su fun s => su fun t => bi (LA D sa s t) * (bi (Nat.beq (ga sa s) i) * XA D sb sa b s t)
/-- the additional crossings that belong to the neighbouring groups `B_j`, `A_j`, and `A_i`, `B_{i+1}` -/
def SQR (j : Nat) : Int := Q4 fun v w s t => bi (Nat.beq (gb sb v) j) * (bi (SR D sb sa v w s t) + bi (SR2 D sb sa v w s t))
def SQL (i : Nat) : Int := Q4 fun v w s t => bi (Nat.beq (ga sa s) i) * (bi (SL D sb sa v w s t) + bi (SL2 D sb sa v w s t))
/-- additional crossings of the wrong edges `O` between opposite groups -/
def side (O : Fin n → Fin m → Bool) : Int :=
  su fun v => su fun w => bi (LB D sb v w) * (rho' (gb sb) (ga sa) (off D sb sa) v * eb O w + eb O v * lam' (gb sb) (ga sa) (off D sb sa) w)
/-- everything that belongs to the wrong edges between opposite groups with `f = 2`, and with `f = 1` -/
def gL : Int := (su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * EL D sb sa q p) + side D sb sa (OL (gb sb) (ga sa) (off D sb sa))
def gR : Int := (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * ER D sb sa q p) + side D sb sa (OR (gb sb) (ga sa) (off D sb sa))

variable {D sb sa} {L a b : Nat}
theorem SXB_nonneg (a j : Nat) : 0 ≤ SXB D sb sa a j := su_nonneg fun _ => su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (Int.mul_nonneg (bi_nonneg _) (XB_nonneg _ _))
theorem SXA_nonneg (b i : Nat) : 0 ≤ SXA D sb sa b i := su_nonneg fun _ => su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (Int.mul_nonneg (bi_nonneg _) (XA_nonneg _ _))
theorem SQR_nonneg (j : Nat) : 0 ≤ SQR D sb sa j :=
  su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (Int.add_nonneg (bi_nonneg _) (bi_nonneg _))
theorem SQL_nonneg (i : Nat) : 0 ≤ SQL D sb sa i :=
  su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (Int.add_nonneg (bi_nonneg _) (bi_nonneg _))
/-- `surplus` as a sum over all groups -/
theorem Close.surplus_eq (h : Close L a b D sb sa) : surplus D sb sa a b =
    (SXB D sb sa a 0 + SXB D sb sa a 1 + SXB D sb sa a 2) + (SXA D sb sa b 0 + SXA D sb sa b 1 + SXA D sb sa b 2) +
      4 * ((SQR D sb sa 0 + SQR D sb sa 1 + SQR D sb sa 2) + (SQL D sb sa 0 + SQL D sb sa 1 + SQL D sb sa 2)) := by
  have e1 : ∀ j, SXB D sb sa a j = su fun v => bi (Nat.beq (gb sb v) j) * su fun w => bi (LB D sb v w) * XB D sb sa a v w := fun j => su_congr fun v => by
    rw [← su_smul]; exact su_congr fun w => Int.mul_left_comm _ _ _
  have e2 : ∀ i, SXA D sb sa b i = su fun s => bi (Nat.beq (ga sa s) i) * su fun t => bi (LA D sa s t) * XA D sb sa b s t := fun j => su_congr fun v => by
    rw [← su_smul]; exact su_congr fun w => Int.mul_left_comm _ _ _
  have e3 : ∀ j, SQR D sb sa j = su fun v => bi (Nat.beq (gb sb v) j) * su fun w => su fun s => su fun t => bi (SR D sb sa v w s t) + bi (SR2 D sb sa v w s t) := fun j => su_congr fun v => by
    rw [← su_smul]; refine su_congr fun w => ?_
    rw [← su_smul]; refine su_congr fun s => ?_
    rw [← su_smul]
  have e4 : ∀ i, SQL D sb sa i = su fun s => bi (Nat.beq (ga sa s) i) * su fun t => su fun v => su fun w => bi (SL D sb sa v w s t) + bi (SL2 D sb sa v w s t) := fun i => by
    unfold SQL
    rw [q4_out]
    refine su_congr fun s => ?_
    rw [← su_smul]; refine su_congr fun t => ?_
    rw [← su_smul]; refine su_congr fun v => ?_
    rw [← su_smul]
  have f3 : Q4 (fun v w s t => bi (SR D sb sa v w s t)) + Q4 (fun v w s t => bi (SR2 D sb sa v w s t)) = su fun v => su fun w => su fun s => su fun t => bi (SR D sb sa v w s t) + bi (SR2 D sb sa v w s t) := (q4_add _ _).symm
  have f4 : Q4 (fun v w s t => bi (SL D sb sa v w s t)) + Q4 (fun v w s t => bi (SL2 D sb sa v w s t)) = su fun s => su fun t => su fun v => su fun w => bi (SL D sb sa v w s t) + bi (SL2 D sb sa v w s t) := by
    rw [← q4_out, q4_add]
  unfold surplus
  rw [e1, e1, e1, e2, e2, e2, e3, e3, e3, e4, e4, e4, f3, f4, ← by_group (gb_lt sb), ← by_group h.ga_lt, ← by_group (gb_lt sb), ← by_group h.ga_lt]
theorem side_total : Q4 (fun v w s t => bi (XR D sb sa v w s t)) + Q4 (fun v w s t => bi (XL D sb sa v w s t)) =
    side D sb sa (OL (gb sb) (ga sa) (off D sb sa)) + side D sb sa (OR (gb sb) (ga sa) (off D sb sa)) := by
  have e : ∀ w, (su fun s => bi (OP D sb sa w s)) = eb (OL (gb sb) (ga sa) (off D sb sa)) w + eb (OR (gb sb) (ga sa) (off D sb sa)) w := fun w => by
    unfold eb; rw [← su_add]; exact su_congr fun s => op_types w s
  unfold side Q4
  rw [← su_add, ← su_add]
  refine su_congr fun v => ?_
  rw [← su_add, ← su_add]
  refine su_congr fun w => ?_
  have e1 : (su fun s => su fun t => bi (XR D sb sa v w s t)) = bi (LB D sb v w) * ((su fun s => bi (OP D sb sa w s)) * rho' (gb sb) (ga sa) (off D sb sa) v) := by
    unfold rho'
    rw [← su_mul, ← su_smul]
    refine su_congr fun s => ?_
    rw [← su_smul]
    refine su_congr fun t => ?_
    unfold XR; rw [bi_and, bi_and, Int.mul_comm (bi (OP D sb sa w s))]
  have e2 : (su fun s => su fun t => bi (XL D sb sa v w s t)) = bi (LB D sb v w) * ((su fun s => bi (OP D sb sa v s)) * lam' (gb sb) (ga sa) (off D sb sa) w) := by
    unfold lam'
    rw [← su_mul, ← su_smul]
    refine su_congr fun s => ?_
    rw [← su_smul]
    refine su_congr fun t => ?_
    unfold XL; rw [bi_and, bi_and]
  rw [e1, e2, e, e]
  grind
/-- **The number of crossings**, split into the two sides and the surplus. The last term on the left side belongs to the pairs of vertices in the wrong order. -/
theorem Close.parts (h : Close L a b D sb sa) :
    tri a (3 * a - m) * tri b (3 * b - n) + 4 * gL D sb sa + 4 * gR D sb sa + surplus D sb sa a b + 2 * Q4 (fun v w s t => bi (DP D sb sa v s w t)) + 4 * (su fun q => su fun p => bi (IV D sb sa q p) * TV (IV D sb sa) (gb sb) (ga sa) (off D sb sa) q p) ≤
      4 * crossings D + 4 * Q4 (fun v w s t => bi (DX D sb sa v s w t)) + (sqd (ga sa) a - (3 * a - m)) * (sqd (gb sb) b - (3 * b - n)) := by
  have k := h.raw'
  have e := side_total (D := D) (sb := sb) (sa := sa)
  unfold gL gR
  omega
/-- `surplus` as a sum over all groups, beginning with the group `c` -/
theorem Close.surplus_rot (h : Close L a b D sb sa) (hc : c < 3) : surplus D sb sa a b =
    (SXB D sb sa a c + SXB D sb sa a (pl c 1) + SXB D sb sa a (pl c 2)) + (SXA D sb sa b c + SXA D sb sa b (pl c 1) + SXA D sb sa b (pl c 2)) +
      4 * ((SQR D sb sa c + SQR D sb sa (pl c 1) + SQR D sb sa (pl c 2)) + (SQL D sb sa c + SQL D sb sa (pl c 1) + SQL D sb sa (pl c 2))) := by
  rw [h.surplus_eq, rot3 (SXB D sb sa a) hc, rot3 (SXA D sb sa b) hc, rot3 (SQR D sb sa) hc, rot3 (SQL D sb sa) hc]
theorem surplus_nonneg : 0 ≤ surplus D sb sa a b := by
  have := surplus_parts (D := D) (sb := sb) (sa := sa) (a := a) (b := b)
  unfold surplus; omega
theorem sxb_le (h : Close L a b D sb sa) {j : Nat} (hj : j < 3) : SXB D sb sa a j ≤ surplus D sb sa a b := by
  have e := h.surplus_eq
  have b0 := SXB_nonneg (D := D) (sb := sb) (sa := sa) a 0
  have b1 := SXB_nonneg (D := D) (sb := sb) (sa := sa) a 1
  have b2 := SXB_nonneg (D := D) (sb := sb) (sa := sa) a 2
  have a0 := SXA_nonneg (D := D) (sb := sb) (sa := sa) b 0
  have a1 := SXA_nonneg (D := D) (sb := sb) (sa := sa) b 1
  have a2 := SXA_nonneg (D := D) (sb := sb) (sa := sa) b 2
  have r0 := SQR_nonneg (D := D) (sb := sb) (sa := sa) 0
  have r1 := SQR_nonneg (D := D) (sb := sb) (sa := sa) 1
  have r2 := SQR_nonneg (D := D) (sb := sb) (sa := sa) 2
  have l0 := SQL_nonneg (D := D) (sb := sb) (sa := sa) 0
  have l1 := SQL_nonneg (D := D) (sb := sb) (sa := sa) 1
  have l2 := SQL_nonneg (D := D) (sb := sb) (sa := sa) 2
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega
theorem sqr_le : 4 * (Q4 fun v w s t => bi (SR D sb sa v w s t)) ≤ surplus D sb sa a b := by
  have := surplus_parts (D := D) (sb := sb) (sa := sa) (a := a) (b := b)
  unfold surplus; omega
/-- there are no pairs in the wrong order with the vertices `v` and `w` -/
theorem nov_two {v w : Fin n} (hv : ∀ t, IV D sb sa v t = false) (hw : ∀ t, IV D sb sa w t = false) (s t : Fin m) : nov (IV D sb sa v s) (IV D sb sa v t) (IV D sb sa w s) (IV D sb sa w t) = true := by
  rw [hv, hv, hw, hw]; rfl
/-- an additional crossing of `B_j` and `A_j` -/
theorem sr_two {v w : Fin n} (hv : ∀ t, IV D sb sa v t = false) (hw : ∀ t, IV D sb sa w t = false) {s t : Fin m} (h1 : LB D sb v w = true) (h2 : LA D sa s t = true) (h3 : ga sa s = gb sb v) (h4 : ga sa t = gb sb v)
    (h5 : off D sb sa v t ≠ off D sb sa v s) (h6 : off D sb sa v t ≠ off D sb sa w t) : SR D sb sa v w s t = true := by
  unfold SR nR slk
  rw [nov_two hv hw, h1, h2, h3, h4, Nat.beq_refl, beq_ne h5, beq_ne h6]; rfl
end
end BookCrossing.Stable
