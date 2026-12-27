import BookCrossing.Exact.Conflict
import BookCrossing.Exact.Few
import BookCrossing.Exact.Large
import BookCrossing.Exact.Letters
import BookCrossing.Exact.Two
/-!
# A group with two missing vertices in both parts

If two vertices are missing in the same group of each part, there are always about `a b` additional crossings:
the words of these groups need many wrong edges between neighbouring groups, and at least two of these needs are in conflict.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- few vertices are near the end of a group -/
theorem few_ends {n : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool} (o : Ord J R) (c : Nat) {B : Int} (hB : 0 ≤ B) : 4 * (su fun v => bi (Nat.beq (J v) c && decide (8 * lf R v < B))) ≤ B + 4 :=
  o.few _ c (fun v r => beq_iff.1 (Bool.and_eq_true_iff.1 r).1) (by decide) (by omega) fun v r => by
    have := of_decide_eq_true (Bool.and_eq_true_iff.1 r).2
    omega
/-- the pairs of vertices in a part `S` of a group -/
theorem pairs_in {n : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool} (o : Ord J R) (S : Fin n → Bool) (c : Nat) (hS : ∀ v, S v = true → J v = c) :
    (su fun v => bi (S v)) * (su fun v => bi (S v)) = (su fun v => bi (S v)) + 2 * su fun v => su fun w => bi (R v w) * bi (S v && S w) := by
  have h := o.square S (fun _ => 1) c hS
  simp only [Int.mul_one, Int.one_mul] at h
  rw [h]
  have e : (su fun w => bi (S w) * su fun x => bi (R x w) * bi (S x)) = su fun v => su fun w => bi (R v w) * bi (S v && S w) := by
    rw [su_comm fun v w => bi (R v w) * bi (S v && S w)]
    exact su_congr fun w => by rw [← su_smul]; exact su_congr fun x => by rw [bi_and]; grind
  rw [e]

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- vertices of a group with wrong edges to the right or to the left neighbour -/
def mb (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (j : Nat) : Int := su fun v => bi (Nat.beq (gb sb v) j && !decide (xr (gb sb) (ga sa) (off D sb sa) v = 0))
def nb (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (j : Nat) : Int := su fun v => bi (Nat.beq (gb sb v) j && !decide (xl (gb sb) (ga sa) (off D sb sa) v = 0))
def ma (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (i : Nat) : Int := su fun s => bi (Nat.beq (ga sa s) i && !decide (yr (gb sb) (ga sa) (off D sb sa) s = 0))
def na (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) (i : Nat) : Int := su fun s => bi (Nat.beq (ga sa s) i && !decide (yl (gb sb) (ga sa) (off D sb sa) s = 0))

theorem large_sq {x B U : Int} (hB : 1000 ≤ B) (h : B ≤ 8 * x) (e : x * x ≤ x + 2 * U) : B * B ≤ 1000 * U := by
  have p := Int.mul_le_mul h (by omega : B - 8 ≤ 8 * (x - 1)) (by omega) (by omega)
  have q := Int.mul_le_mul_of_nonneg_right hB (by omega : 0 ≤ B)
  grind
/-- many pairs in a part `S` of a group that cost something -/
theorem Close.unb_b (h : Close L a b D sb sa) (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0) (hb : 1000 ≤ b) (S : Fin n → Bool) (c : Nat) (hS : ∀ v, S v = true → gb sb v = c)
    (hU : ∀ v w, LB D sb v w = true → S v = true → S w = true → 4 ≤ KB a D sb sa v w) :
    (b : Int) ≤ 8 * (su fun v => bi (S v)) → (b : Int) * b ≤ 250 * slack a b D sb sa := by
  intro g
  have k := pairs_in (ord_b (D := D) h.rb) S c hS
  have u : 4 * (su fun v => su fun w => bi (LB D sb v w) * bi (S v && S w)) ≤ su fun v => su fun w => bi (LB D sb v w) * KB a D sb sa v w := by
    rw [← su_smul]
    refine su_le fun v => ?_
    rw [← su_smul]
    refine su_le fun w => ?_
    rw [Int.mul_left_comm]
    refine bi_mul_le fun r => ?_
    cases e : (S v && S w)
    · exact kb_nonneg hX v w
    · have e := Bool.and_eq_true_iff.1 e
      exact hU v w r e.1 e.2
  have p := slack_parts (D := D) hX hY
  have q := large_sq (by omega) g (Int.le_of_eq k)
  unfold slack
  omega
theorem Close.unb_a (h : Close L a b D sb sa) (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0) (ha : 1000 ≤ a) (S : Fin m → Bool) (c : Nat) (hS : ∀ v, S v = true → ga sa v = c)
    (hU : ∀ v w, LA D sa v w = true → S v = true → S w = true → 4 ≤ KA b D sb sa v w) :
    (a : Int) ≤ 8 * (su fun v => bi (S v)) → (a : Int) * a ≤ 250 * slack a b D sb sa := by
  intro g
  have k := pairs_in (ord_a (D := D) h.ra) S c hS
  have u : 4 * (su fun v => su fun w => bi (LA D sa v w) * bi (S v && S w)) ≤ su fun v => su fun w => bi (LA D sa v w) * KA b D sb sa v w := by
    rw [← su_smul]
    refine su_le fun v => ?_
    rw [← su_smul]
    refine su_le fun w => ?_
    rw [Int.mul_left_comm]
    refine bi_mul_le fun r => ?_
    cases e : (S v && S w)
    · exact ka_nonneg hY v w
    · have e := Bool.and_eq_true_iff.1 e
      exact hU v w r e.1 e.2
  have p := slack_parts (D := D) hX hY
  have q := large_sq (by omega) g (Int.le_of_eq k)
  unfold slack
  omega

theorem split_group {n : Nat} (J : Fin n → Nat) (c : Nat) (p : Fin n → Bool) : (su fun v => bi (Nat.beq (J v) c && p v)) + (su fun v => bi (Nat.beq (J v) c && !p v)) = gs J c := by
  unfold gs
  rw [← su_add]
  exact su_congr fun v => by cases Nat.beq (J v) c <;> cases p v <;> rfl
theorem split_group2 {n : Nat} (J : Fin n → Nat) (c : Nat) (p q : Fin n → Bool) : gs J c ≤ (su fun v => bi (Nat.beq (J v) c && (p v && q v))) + (su fun v => bi (Nat.beq (J v) c && !p v)) + (su fun v => bi (Nat.beq (J v) c && !q v)) := by
  unfold gs
  rw [← su_add, ← su_add]
  exact su_le fun v => by cases Nat.beq (J v) c <;> cases p v <;> cases q v <;> decide

theorem no_edges {v : Fin n} : (xr (gb sb) (ga sa) (off D sb sa) v = 0 → rho (gb sb) (ga sa) (off D sb sa) v = 0 ∧ rho' (gb sb) (ga sa) (off D sb sa) v = 0) ∧
    (xl (gb sb) (ga sa) (off D sb sa) v = 0 → lam (gb sb) (ga sa) (off D sb sa) v = 0 ∧ lam' (gb sb) (ga sa) (off D sb sa) v = 0) := by
  have h1 := xr_eq (off_lt D sb sa) (J := gb sb) (I := ga sa) v
  have h2 := xl_eq (off_lt D sb sa) (J := gb sb) (I := ga sa) v
  have h3 := edges_b (J := gb sb) (I := ga sa) (f := off D sb sa) v
  omega
theorem no_edges_a {t : Fin m} : (yr (gb sb) (ga sa) (off D sb sa) t = 0 → mu (gb sb) (ga sa) (off D sb sa) t = 0 ∧ mu' (gb sb) (ga sa) (off D sb sa) t = 0) ∧
    (yl (gb sb) (ga sa) (off D sb sa) t = 0 → sig (gb sb) (ga sa) (off D sb sa) t = 0 ∧ sig' (gb sb) (ga sa) (off D sb sa) t = 0) := by
  have h1 := yr_eq (off_lt D sb sa) (J := gb sb) (I := ga sa) t
  have h2 := yl_eq (off_lt D sb sa) (J := gb sb) (I := ga sa) t
  have h3 := edges_a (J := gb sb) (I := ga sa) (f := off D sb sa) t
  omega

/-- **What the words of the second part need**, if two vertices are missing in the group `i` of the first part. -/
theorem Close.need_b (h : Close L a b D sb sa) (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0) (hb : 1000 ≤ b) (hb2 : ∀ j, j < 3 → -2 ≤ dev (gb sb) b j) {i : Nat} (hi : i < 3) (e : dev (ga sa) a i = -2)
    (hU : ¬(b : Int) * b ≤ 250 * slack a b D sb sa) :
    3 * (b : Int) ≤ 8 * nb D sb sa i ∧ 3 * (b : Int) ≤ 8 * mb D sb sa (pl i 1) ∧ (3 * (b : Int) ≤ 8 * mb D sb sa (pl i 2) ∨ 3 * (b : Int) ≤ 8 * nb D sb sa (pl i 2)) := by
  have pp := pl_12 hi
  refine ⟨?_, ?_, ?_⟩
  · have k := mt (h.unb_b hX hY hb (fun v => Nat.beq (gb sb v) i && decide (xl (gb sb) (ga sa) (off D sb sa) v = 0)) i (fun v r => beq_iff.1 (Bool.and_eq_true_iff.1 r).1) fun v w r r1 r2 => by
      have r1 := Bool.and_eq_true_iff.1 r1
      have r2 := Bool.and_eq_true_iff.1 r2
      exact h.kb_four hX r (Or.inl ⟨by rw [beq_iff.1 r1.1]; exact e, (no_edges.2 (of_decide_eq_true r2.2)).2⟩)) hU
    have s := split_group (gb sb) i fun v => decide (xl (gb sb) (ga sa) (off D sb sa) v = 0)
    have t := hb2 i hi
    unfold dev at t; unfold nb; omega
  · have k := mt (h.unb_b hX hY hb (fun v => Nat.beq (gb sb v) (pl i 1) && decide (xr (gb sb) (ga sa) (off D sb sa) v = 0)) (pl i 1) (fun v r => beq_iff.1 (Bool.and_eq_true_iff.1 r).1) fun v w r r1 r2 => by
      have r1 := Bool.and_eq_true_iff.1 r1
      exact h.kb_four hX r (Or.inr (Or.inl ⟨by rw [beq_iff.1 r1.1, pp.2.1]; exact e, (no_edges.1 (of_decide_eq_true r1.2)).2⟩))) hU
    have s := split_group (gb sb) (pl i 1) fun v => decide (xr (gb sb) (ga sa) (off D sb sa) v = 0)
    have t := hb2 (pl i 1) (pl_lt _ _)
    unfold dev at t; unfold mb; omega
  · have k := mt (h.unb_b hX hY hb (fun v => Nat.beq (gb sb v) (pl i 2) && (decide (xr (gb sb) (ga sa) (off D sb sa) v = 0) && decide (xl (gb sb) (ga sa) (off D sb sa) v = 0))) (pl i 2) (fun v r => beq_iff.1 (Bool.and_eq_true_iff.1 r).1) fun v w r r1 r2 => by
      have r1 := Bool.and_eq_true_iff.1 r1
      have r2 := Bool.and_eq_true_iff.1 r2
      exact h.kb_four hX r (Or.inr (Or.inr ⟨by rw [beq_iff.1 r1.1, pp.2.2.1]; exact e, (no_edges.1 (of_decide_eq_true (Bool.and_eq_true_iff.1 r1.2).1)).1, (no_edges.2 (of_decide_eq_true (Bool.and_eq_true_iff.1 r2.2).2)).1⟩))) hU
    have s := split_group2 (gb sb) (pl i 2) (fun v => decide (xr (gb sb) (ga sa) (off D sb sa) v = 0)) fun v => decide (xl (gb sb) (ga sa) (off D sb sa) v = 0)
    have t := hb2 (pl i 2) (pl_lt _ _)
    unfold dev at t; unfold mb nb; omega
/-- **What the words of the first part need**, if two vertices are missing in the group `j` of the second part. -/
theorem Close.need_a (h : Close L a b D sb sa) (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0) (ha : 1000 ≤ a) (ha2 : ∀ j, j < 3 → -2 ≤ dev (ga sa) a j) {j : Nat} (hj : j < 3) (e : dev (gb sb) b j = -2)
    (hU : ¬(a : Int) * a ≤ 250 * slack a b D sb sa) :
    3 * (a : Int) ≤ 8 * na D sb sa (pl j 2) ∧ 3 * (a : Int) ≤ 8 * ma D sb sa j ∧ (3 * (a : Int) ≤ 8 * ma D sb sa (pl j 1) ∨ 3 * (a : Int) ≤ 8 * na D sb sa (pl j 1)) := by
  have pp := pl_12 hj
  refine ⟨?_, ?_, ?_⟩
  · have k := mt (h.unb_a hX hY ha (fun v => Nat.beq (ga sa v) (pl j 2) && decide (yl (gb sb) (ga sa) (off D sb sa) v = 0)) (pl j 2) (fun v r => beq_iff.1 (Bool.and_eq_true_iff.1 r).1) fun v w r r1 r2 => by
      have r1 := Bool.and_eq_true_iff.1 r1
      have r2 := Bool.and_eq_true_iff.1 r2
      exact h.ka_four hY r (Or.inr (Or.inl ⟨by rw [beq_iff.1 r1.1, pp.2.2.1]; exact e, (no_edges_a.2 (of_decide_eq_true r2.2)).2⟩))) hU
    have s := split_group (ga sa) (pl j 2) fun v => decide (yl (gb sb) (ga sa) (off D sb sa) v = 0)
    have t := ha2 (pl j 2) (pl_lt _ _)
    unfold dev at t; unfold na; omega
  · have k := mt (h.unb_a hX hY ha (fun v => Nat.beq (ga sa v) j && decide (yr (gb sb) (ga sa) (off D sb sa) v = 0)) j (fun v r => beq_iff.1 (Bool.and_eq_true_iff.1 r).1) fun v w r r1 r2 => by
      have r1 := Bool.and_eq_true_iff.1 r1
      exact h.ka_four hY r (Or.inl ⟨by rw [beq_iff.1 r1.1]; exact e, (no_edges_a.1 (of_decide_eq_true r1.2)).2⟩)) hU
    have s := split_group (ga sa) j fun v => decide (yr (gb sb) (ga sa) (off D sb sa) v = 0)
    have t := ha2 j hj
    unfold dev at t; unfold ma; omega
  · have k := mt (h.unb_a hX hY ha (fun v => Nat.beq (ga sa v) (pl j 1) && (decide (yr (gb sb) (ga sa) (off D sb sa) v = 0) && decide (yl (gb sb) (ga sa) (off D sb sa) v = 0))) (pl j 1) (fun v r => beq_iff.1 (Bool.and_eq_true_iff.1 r).1) fun v w r r1 r2 => by
      have r1 := Bool.and_eq_true_iff.1 r1
      have r2 := Bool.and_eq_true_iff.1 r2
      exact h.ka_four hY r (Or.inr (Or.inr ⟨by rw [beq_iff.1 r1.1, pp.2.1]; exact e, (no_edges_a.1 (of_decide_eq_true (Bool.and_eq_true_iff.1 r1.2).1)).1, (no_edges_a.2 (of_decide_eq_true (Bool.and_eq_true_iff.1 r2.2).2)).1⟩))) hU
    have s := split_group2 (ga sa) (pl j 1) (fun v => decide (yr (gb sb) (ga sa) (off D sb sa) v = 0)) fun v => decide (yl (gb sb) (ga sa) (off D sb sa) v = 0)
    have t := ha2 (pl j 1) (pl_lt _ _)
    unfold dev at t; unfold ma na; omega

theorem nov_false {D : BookDrawing m n 3} (hI : ∀ q p, IV D sb sa q p = false) (v w : Fin n) (s t : Fin m) : nov (IV D sb sa v s) (IV D sb sa v t) (IV D sb sa w s) (IV D sb sa w t) = true := by
  rw [hI, hI, hI, hI]; rfl
theorem cut_ends {n : Nat} (J : Fin n → Nat) (c : Nat) (p q : Fin n → Bool) : (su fun v => bi (Nat.beq (J v) c && p v)) ≤ (su fun v => bi (Nat.beq (J v) c && (p v && !q v))) + su fun v => bi (Nat.beq (J v) c && q v) := by
  rw [← su_add]
  exact su_le fun v => by cases Nat.beq (J v) c <;> cases p v <;> cases q v <;> decide
theorem large_mul {x y a b S : Int} (ha : 1000 ≤ a) (hb : 1000 ≤ b) (hx : b - 8 ≤ 8 * x) (hy : a - 8 ≤ 8 * y) (h : x * (1000 * y - a) ≤ 1000 * S) : a * b ≤ 1000 * S := by
  have p := Int.mul_le_mul (by omega : b ≤ 9 * x) (by omega : 9 * a ≤ 1000 * y - a) (by omega) (by omega)
  grind

/-- **The conflict between `B_j` and `A_j`.** -/
theorem Close.clash_b (h : Close L a b D sb sa) (hL : 1000 ≤ L) (ha : 1000 ≤ a) (hb : 1000 ≤ b) (hI : ∀ q p, IV D sb sa q p = false) {j : Nat}
    (g1 : 3 * (b : Int) ≤ 8 * mb D sb sa j) (g2 : 3 * (a : Int) ≤ 8 * na D sb sa j) : (a : Int) * b ≤ 1000 * Q4 fun v w s t => bi (SR D sb sa v w s t) := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have c := conflict (f := off D sb sa) ob oa (j := j) (i := j) (a := a) (b := b) (L := L) (by omega) (by omega) (by omega)
    (fun v r g => by have := h.right_b v g; unfold xr at this; rw [r] at this; exact this)
    (fun t r g => by have := h.left_a t g; unfold yl at this; rw [r] at this; exact this)
    (fun v => Nat.beq (gb sb v) j && (!decide (xr (gb sb) (ga sa) (off D sb sa) v = 0) && !decide (8 * rg (LB D sb) v < (b : Int))))
    (fun t => Nat.beq (ga sa t) j && (!decide (yl (gb sb) (ga sa) (off D sb sa) t = 0) && !decide (8 * lf (LA D sa) t < (a : Int))))
    (fun v r => by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff] at r
      obtain ⟨r1, r2, r3⟩ := r
      have r4 : 0 ≤ xr (gb sb) (ga sa) (off D sb sa) v := su_nonneg fun _ => bi_nonneg _
      refine ⟨r1, by omega, ?_⟩
      have : 1 ≤ xr (gb sb) (ga sa) (off D sb sa) v := by omega
      unfold xr at this; rw [r1] at this; exact this)
    (fun v r => by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff] at r
      obtain ⟨r1, r2, r3⟩ := r
      have r4 : 0 ≤ yl (gb sb) (ga sa) (off D sb sa) v := su_nonneg fun _ => bi_nonneg _
      refine ⟨r1, by omega, ?_⟩
      have : 1 ≤ yl (gb sb) (ga sa) (off D sb sa) v := by omega
      unfold yl at this; rw [r1] at this; exact this)
  have le : (Q4 fun v w s t => bi (SK (gb sb) (ga sa) (LB D sb) (LA D sa) (off D sb sa) j j v w s t)) ≤ Q4 fun v w s t => bi (SR D sb sa v w s t) :=
    su_le fun v => su_le fun w => su_le fun s => su_le fun t => bi_le fun r => by
      unfold SK at r
      have r := Bool.and_eq_true_iff.1 r
      have r1 := Bool.and_eq_true_iff.1 r.1
      have r2 := Bool.and_eq_true_iff.1 r.2
      have r3 := Bool.and_eq_true_iff.1 r2.1
      have e1 := beq_iff.1 r1.1
      have e2 := beq_iff.1 r1.2
      have e3 := oa.grp s t r3.2
      unfold SR nR
      rw [nov_false hI, r2.1, r2.2, ← e3, e2, e1, Nat.beq_refl]; rfl
  have k1 := cut_ends (gb sb) j (fun v => !decide (xr (gb sb) (ga sa) (off D sb sa) v = 0)) fun v => decide (8 * rg (LB D sb) v < (b : Int))
  have k2 := cut_ends (ga sa) j (fun v => !decide (yl (gb sb) (ga sa) (off D sb sa) v = 0)) fun v => decide (8 * lf (LA D sa) v < (a : Int))
  have k3 := few_ends ob.rev j (B := b) (by omega)
  have k4 := few_ends oa j (B := a) (by omega)
  have k3 : 4 * (su fun v => bi (Nat.beq (gb sb v) j && decide (8 * rg (LB D sb) v < (b : Int)))) ≤ (b : Int) + 4 := k3
  unfold mb at g1
  unfold na at g2
  rcases c with c | c
  · omega
  · have := large_mul (a := a) (b := b) (by omega) (by omega) (by omega) (by omega) c
    omega
/-- **The conflict between `A_i` and `B_{i+1}`.** -/
theorem Close.clash_a (h : Close L a b D sb sa) (hL : 1000 ≤ L) (ha : 1000 ≤ a) (hb : 1000 ≤ b) (hI : ∀ q p, IV D sb sa q p = false) {i : Nat} (hi : i < 3)
    (g1 : 3 * (a : Int) ≤ 8 * ma D sb sa i) (g2 : 3 * (b : Int) ≤ 8 * nb D sb sa (pl i 1)) : (a : Int) * b ≤ 1000 * Q4 fun v w s t => bi (SL D sb sa v w s t) := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have pp := pl_12 hi
  have c := conflict (f := fun s v => off D sb sa v s) oa ob (j := i) (i := pl i 1) (a := b) (b := a) (L := L) (by omega) (by omega) (by omega)
    (fun v r g => by have := h.right_a v g; unfold yr at this; rw [r] at this; exact this)
    (fun t r g => by have := h.left_b t g; unfold xl at this; rw [r, pp.2.1] at this; exact this)
    (fun v => Nat.beq (ga sa v) i && (!decide (yr (gb sb) (ga sa) (off D sb sa) v = 0) && !decide (8 * rg (LA D sa) v < (a : Int))))
    (fun t => Nat.beq (gb sb t) (pl i 1) && (!decide (xl (gb sb) (ga sa) (off D sb sa) t = 0) && !decide (8 * lf (LB D sb) t < (b : Int))))
    (fun v r => by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff] at r
      obtain ⟨r1, r2, r3⟩ := r
      have r4 : 0 ≤ yr (gb sb) (ga sa) (off D sb sa) v := su_nonneg fun _ => bi_nonneg _
      refine ⟨r1, by omega, ?_⟩
      have : 1 ≤ yr (gb sb) (ga sa) (off D sb sa) v := by omega
      unfold yr at this; rw [r1] at this; exact this)
    (fun v r => by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff] at r
      obtain ⟨r1, r2, r3⟩ := r
      have r4 : 0 ≤ xl (gb sb) (ga sa) (off D sb sa) v := su_nonneg fun _ => bi_nonneg _
      refine ⟨r1, by omega, ?_⟩
      have : 1 ≤ xl (gb sb) (ga sa) (off D sb sa) v := by omega
      unfold xl at this; rw [r1, pp.2.1] at this; exact this)
  have le : (Q4 fun s t v w => bi (SK (ga sa) (gb sb) (LA D sa) (LB D sb) (fun s v => off D sb sa v s) i (pl i 1) s t v w)) ≤ Q4 fun v w s t => bi (SL D sb sa v w s t) := by
    have e : (Q4 fun v w s t => bi (SL D sb sa v w s t)) = Q4 fun s t v w => bi (SL D sb sa v w s t) := by
      unfold Q4
      rw [su_congr fun v => su_comm _, su_comm]
      refine su_congr fun s => ?_
      rw [su_congr fun v => su_comm _, su_comm]
    rw [e]
    refine su_le fun s => su_le fun t => su_le fun v => su_le fun w => bi_le fun r => ?_
    unfold SK at r
    have r := Bool.and_eq_true_iff.1 r
    have r1 := Bool.and_eq_true_iff.1 r.1
    have r2 := Bool.and_eq_true_iff.1 r.2
    have r3 := Bool.and_eq_true_iff.1 r2.1
    have e1 := beq_iff.1 r1.1
    have e2 := beq_iff.1 r1.2
    have e3 := oa.grp s t r3.1
    unfold SL nL
    rw [nov_false hI, r3.1, r3.2, r2.2, ← e3, e2, e1, Nat.beq_refl]; rfl
  have k1 := cut_ends (ga sa) i (fun v => !decide (yr (gb sb) (ga sa) (off D sb sa) v = 0)) fun v => decide (8 * rg (LA D sa) v < (a : Int))
  have k2 := cut_ends (gb sb) (pl i 1) (fun v => !decide (xl (gb sb) (ga sa) (off D sb sa) v = 0)) fun v => decide (8 * lf (LB D sb) v < (b : Int))
  have k3 := few_ends oa.rev i (B := a) (by omega)
  have k4 := few_ends ob (pl i 1) (B := b) (by omega)
  have k3 : 4 * (su fun v => bi (Nat.beq (ga sa v) i && decide (8 * rg (LA D sa) v < (a : Int)))) ≤ (a : Int) + 4 := k3
  unfold ma at g1
  unfold nb at g2
  rw [Int.mul_comm (a : Int) b]
  rcases c with c | c
  · omega
  · have := large_mul (a := b) (b := a) (by omega) (by omega) (by omega) (by omega) c
    omega

/-- **Two missing vertices in the same group of both parts**: there are many additional crossings. -/
theorem Close.both_cost (h : Close L a b D sb sa) (hL : 1000 ≤ L) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2) (ha : 1000 ≤ a) (hb : 1000 ≤ b) (hX : excess (ga sa) a = 0) (hY : excess (gb sb) b = 0)
    (hI : ∀ q p, IV D sb sa q p = false) {i j : Nat} (hi : i < 3) (hj : j < 3) (ei : dev (ga sa) a i = -2) (ej : dev (gb sb) b j = -2) :
    (b : Int) * b ≤ 250 * slack a b D sb sa ∨ (a : Int) * a ≤ 250 * slack a b D sb sa ∨ (a : Int) * b ≤ 250 * slack a b D sb sa := by
  by_cases q1 : (b : Int) * b ≤ 250 * slack a b D sb sa
  · exact Or.inl q1
  · by_cases q2 : (a : Int) * a ≤ 250 * slack a b D sb sa
    · exact Or.inr (Or.inl q2)
    · right; right
      have n1 := h.need_b hX hY hb (fun j hj => dev_two (gb_lt sb) hY hn2 hj) hi ei q1
      have n2 := h.need_a hX hY ha (fun j hj => dev_two h.ga_lt hX hm2 hj) hj ej q2
      have p := slack_parts (D := D) hX hY
      have c : ((a : Int) * b ≤ 1000 * Q4 fun v w s t => bi (SR D sb sa v w s t)) ∨ (a : Int) * b ≤ 1000 * Q4 fun v w s t => bi (SL D sb sa v w s t) := by
        have b0 := h.clash_b hL ha hb hI (j := 0)
        have b1 := h.clash_b hL ha hb hI (j := 1)
        have b2 := h.clash_b hL ha hb hI (j := 2)
        have a0 := h.clash_a hL ha hb hI (i := 0) (by decide)
        have a1 := h.clash_a hL ha hb hI (i := 1) (by decide)
        have a2 := h.clash_a hL ha hb hI (i := 2) (by decide)
        rw [show pl 0 1 = 1 from rfl] at a0
        rw [show pl 1 1 = 2 from rfl] at a1
        rw [show pl 2 1 = 0 from rfl] at a2
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
          simp only [show pl 0 1 = 1 from rfl, show pl 0 2 = 2 from rfl, show pl 1 1 = 2 from rfl, show pl 1 2 = 0 from rfl, show pl 2 1 = 0 from rfl, show pl 2 2 = 1 from rfl] at n1 n2 <;> omega
      unfold slack
      omega
end
/-! ## The lower bound -/
theorem corner_low {a b h0 h1 e1 e2 : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (h0' : h0 ≤ 0) (h1' : h1 ≤ 0) (h1'' : -2 ≤ h1) (e1' : e1 ≤ 0) (e2' : e2 ≤ 0) (e2'' : -2 ≤ e2) : -(a + b + 1) ≤ corner a b h0 h1 e1 e2 := by
  rw [corner_eq]
  have p1 := Int.mul_nonneg hb (by omega : 0 ≤ e2 + 1 + 1)
  have p2 := Int.mul_nonneg ha (by omega : 0 ≤ h1 + 1 + 1)
  have p3 := mul_np h1' e2'
  have p4 := mul_np e1' h0'
  grind

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- a lower bound for the values of all wrong edges -/
theorem edges_ge (O : Fin n → Fin m → Bool) (V : Fin n → Fin m → Int) {v : Int} (h : ∀ q p, O q p = true → v ≤ V q p) : v * ct O ≤ su fun q => su fun p => bi (O q p) * V q p := by
  unfold ct
  rw [← su_smul]
  refine su_le fun q => ?_
  rw [← su_smul]
  refine su_le fun p => ?_
  rw [Int.mul_comm]
  exact bi_mul_le fun r => h q p r

/-- **The lower bound if two vertices are missing in the same group of each part.** -/
theorem Few.both (h : Few 2000000 L a b D sb sa) {s : Int} (z : Sized L a b s) (hL : 1000 ≤ L) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2)
    {i j : Nat} (hi : i < 3) (hj : j < 3) (ei : dev (ga sa) a i = -2) (ej : dev (gb sb) b j = -2) : tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D := by
  have z1 := z.a0
  have z2 := z.b0
  have z3 := z.s1
  have z4 := z.s2
  have z5 := z.aa
  have z6 := z.bb
  have z7 := z.cc
  rw [KC_val] at z3 z4 z5 z6 z7
  have t := h.near.total_few hm2 hn2 h.hX h.hY h.hM h.hI
  rw [KC_val] at t
  have c := h.near.both_cost hL hm2 hn2 (by omega) (by omega) h.hX h.hY h.hI hi hj ei ej
  have e2 := fun j (hj : j < 3) => dev_two h.near.ga_lt h.hX hm2 hj
  have e0 := fun j (hj : j < 3) => dev_neg h.hX hj
  have h2 := fun j (hj : j < 3) => dev_two (gb_lt sb) h.hY hn2 hj
  have h0 := fun j (hj : j < 3) => dev_neg h.hY hj
  -- all wrong edges between opposite groups together
  have v1 := edges_ge (OL (gb sb) (ga sa) (off D sb sa)) (GL a b D sb sa) (v := -((a : Int) + b + 1)) fun q p r => by
    have k := corner_low (a := a) (b := b) (by omega) (by omega) (h0 _ (gb_lt sb q)) (h0 _ (pl_lt (gb sb q) 1)) (h2 _ (pl_lt (gb sb q) 1)) (e0 _ (pl_lt (gb sb q) 1)) (e0 _ (pl_lt (gb sb q) 2)) (e2 _ (pl_lt (gb sb q) 2))
    rcases h.near.GL_ge hL hm2 hn2 (by omega) (by omega) h.hX h.hY z.s0 z.s0 z.sa z.sb (G := 0) (by omega) (by omega) (by omega) (by omega) (by omega) q p r with x | x <;> omega
  have v2 := edges_ge (OR (gb sb) (ga sa) (off D sb sa)) (GR a b D sb sa) (v := -((a : Int) + b + 1)) fun q p r => by
    have k := corner_low (a := a) (b := b) (by omega) (by omega) (h0 _ (gb_lt sb q)) (h0 _ (pl_lt (gb sb q) 2)) (h2 _ (pl_lt (gb sb q) 2)) (e0 _ (pl_lt (gb sb q) 1)) (e0 _ (gb_lt sb q)) (e2 _ (gb_lt sb q))
    rcases h.near.GR_ge hL hm2 hn2 (by omega) (by omega) h.hX h.hY z.s0 z.s0 z.sa z.sb (G := 0) (by omega) (by omega) (by omega) (by omega) (by omega) q p r with x | x <;> omega
  have u := Int.mul_le_mul_of_nonneg_left (by rw [ct_types]; exact h.hM : ct (OL (gb sb) (ga sa) (off D sb sa)) + ct (OR (gb sb) (ga sa) (off D sb sa)) ≤ 2000000) (by omega : 0 ≤ (a : Int) + b + 1)
  rw [Int.neg_mul] at v1 v2
  rw [Int.mul_add] at u
  rcases c with c | c | c <;> omega

/-- **The lower bound if no two vertices are missing in the same group.** -/
theorem Few.none (h : Few 2000000 L a b D sb sa) {s : Int} (z : Sized L a b s) (hL : 1000 ≤ L) (hm2 : 3 * a ≤ m + 2) (hn2 : 3 * b ≤ n + 2)
    (ei : ∀ i, i < 3 → -1 ≤ dev (ga sa) a i) (ej : ∀ j, j < 3 → -1 ≤ dev (gb sb) b j) : tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * crossings D + KC 2000000 := by
  have z1 := z.a0
  have z2 := z.b0
  have z3 := z.s1
  have z4 := z.s2
  rw [KC_val] at z3 z4
  have sl := slack_nonneg (D := D) h.hX h.hY
  have t := h.near.total_few hm2 hn2 h.hX h.hY h.hM h.hI
  have e0 := fun j (hj : j < 3) => dev_neg h.hX hj
  have h0 := fun j (hj : j < 3) => dev_neg h.hY hj
  have v1 := edges_ge (OL (gb sb) (ga sa) (off D sb sa)) (GL a b D sb sa) (v := 0) fun q p r => by
    have k := corner_one (a := a) (b := b) (by omega) (by omega) (h0 _ (pl_lt (gb sb q) 1)) (ej _ (pl_lt (gb sb q) 1)) (h0 _ (gb_lt sb q)) (e0 _ (pl_lt (gb sb q) 1)) (ei _ (pl_lt (gb sb q) 2)) (e0 _ (pl_lt (gb sb q) 2))
    rcases h.near.GL_ge hL hm2 hn2 (by omega) (by omega) h.hX h.hY z.s0 z.s0 z.sa z.sb (G := 0) (by omega) (by omega) (by omega) (by omega) (by omega) q p r with x | x <;> omega
  have v2 := edges_ge (OR (gb sb) (ga sa) (off D sb sa)) (GR a b D sb sa) (v := 0) fun q p r => by
    have k := corner_one (a := a) (b := b) (by omega) (by omega) (h0 _ (pl_lt (gb sb q) 2)) (ej _ (pl_lt (gb sb q) 2)) (h0 _ (gb_lt sb q)) (e0 _ (pl_lt (gb sb q) 1)) (ei _ (gb_lt sb q)) (e0 _ (gb_lt sb q))
    rcases h.near.GR_ge hL hm2 hn2 (by omega) (by omega) h.hX h.hY z.s0 z.s0 z.sa z.sb (G := 0) (by omega) (by omega) (by omega) (by omega) (by omega) q p r with x | x <;> omega
  rw [Int.zero_mul] at v1 v2
  omega
end
end BookCrossing.Stable
