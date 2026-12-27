import BookCrossing.Quad.Point
import BookCrossing.Quad.Sizes
/-!
# Wrong edges

`f v s` is the page of the edge `v s` minus its page in the construction. There are two types of wrong edges between opposite groups, with `f = 2` (`OL`) and `f = 1` (`OR`). The mirror image exchanges them.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {n m : Nat} (J : Fin n → Nat) (I : Fin m → Nat) (f : Fin n → Fin m → Nat)
/-- wrong edges between opposite groups with `f = 2` -/
def OL (q : Fin n) (p : Fin m) : Bool := Nat.beq (I p) (pl (J q) 1) && Nat.beq (f q p) 2
/-- wrong edges between opposite groups with `f = 1` -/
def OR (q : Fin n) (p : Fin m) : Bool := Nat.beq (I p) (pl (J q) 1) && Nat.beq (f q p) 1
/-! numbers of wrong edges to the neighbouring groups -/
def rho (v : Fin n) : Int := su fun t => bi (Nat.beq (I t) (J v) && Nat.beq (f v t) 1)
def lam (v : Fin n) : Int := su fun t => bi (Nat.beq (I t) (pl (J v) 2) && Nat.beq (f v t) 2)
def sig (t : Fin m) : Int := su fun w => bi (Nat.beq (J w) (I t) && Nat.beq (f w t) 2)
def mu (t : Fin m) : Int := su fun w => bi (Nat.beq (J w) (pl (I t) 1) && Nat.beq (f w t) 1)
def xr (w : Fin n) : Int := su fun t => bi (Nat.beq (I t) (J w) && !Nat.beq (f w t) 0)
def xl (w : Fin n) : Int := su fun t => bi (Nat.beq (I t) (pl (J w) 2) && !Nat.beq (f w t) 0)
def yl (t : Fin m) : Int := su fun w => bi (Nat.beq (J w) (I t) && !Nat.beq (f w t) 0)
def yr (t : Fin m) : Int := su fun w => bi (Nat.beq (J w) (pl (I t) 1) && !Nat.beq (f w t) 0)
variable {J I f}
theorem ol_iff {n m : Nat} {J : Fin n → Nat} {I : Fin m → Nat} {f : Fin n → Fin m → Nat} {q : Fin n} {p : Fin m} (h : OL J I f q p = true) : I p = pl (J q) 1 := beq_iff.1 (Bool.and_eq_true_iff.1 h).1
theorem or_iff {n m : Nat} {J : Fin n → Nat} {I : Fin m → Nat} {f : Fin n → Fin m → Nat} {q : Fin n} {p : Fin m} (h : OR J I f q p = true) : I p = pl (J q) 1 := beq_iff.1 (Bool.and_eq_true_iff.1 h).1
theorem opp_rev {i j : Nat} (hj : j < 3) (h : i = pl j 1) : j = pl i 2 := by
  have h : i = (j + 1) % 3 := h
  show j = (i + 2) % 3; omega
end

/-! ## A set of edges -/
section
variable {n m : Nat} (O : Fin n → Fin m → Bool)
/-- the number of edges -/
def ct (O : Fin n → Fin m → Bool) : Int := su fun q => su fun p => bi (O q p)
/-- the number of wrong edges at `q` -/
def eb (q : Fin n) : Int := su fun p => bi (O q p)
/-- the number of wrong edges at `p` -/
def ea (p : Fin m) : Int := su fun q => bi (O q p)
theorem eb_nonneg (q : Fin n) : 0 ≤ eb O q := su_nonneg fun _ => bi_nonneg _
theorem ea_nonneg (p : Fin m) : 0 ≤ ea O p := su_nonneg fun _ => bi_nonneg _
theorem ct_nonneg (O : Fin n → Fin m → Bool) : 0 ≤ ct O := su_nonneg fun _ => su_nonneg fun _ => bi_nonneg _
theorem ea_eb (O : Fin n → Fin m → Bool) : su (ea O) = su (eb O) := (su_comm fun q p => bi (O q p)).symm
theorem eb_ct {n m : Nat} (O : Fin n → Fin m → Bool) (q : Fin n) : eb O q ≤ ct O := su_ge (F := fun q => su fun p => bi (O q p)) (fun _ => su_nonneg fun _ => bi_nonneg _) q
theorem ea_ct {n m : Nat} (O : Fin n → Fin m → Bool) (p : Fin m) : ea O p ≤ ct O := by
  have := su_ge (F := fun p => su fun q => bi (O q p)) (fun _ => su_nonneg fun _ => bi_nonneg _) p
  rw [← su_comm fun q p => bi (O q p)] at this; exact this
theorem ct_zero {O : Fin n → Fin m → Bool} (h : ct O = 0) (q : Fin n) (p : Fin m) : O q p = false := by
  cases r : O q p
  · rfl
  · exfalso
    have := su_ge2 (F := fun q p => bi (O q p)) (fun _ _ => bi_nonneg _) q p
    rw [r] at this
    unfold ct at h
    rw [h] at this
    exact absurd this (by decide)
theorem ct_exists {n m : Nat} {O : Fin n → Fin m → Bool} (h : 1 ≤ ct O) : ∃ q p, O q p = true := by
  by_cases g : ∃ q p, O q p = true
  · exact g
  · have : ct O = 0 := su_zero fun q => su_zero fun p => bi_false (Bool.eq_false_iff.2 fun e => g ⟨q, p, e⟩)
    omega
/-- the weight of the edges -/
theorem weight_ge (O : Fin n → Fin m → Bool) (A : Fin n → Fin m → Int) (s k : Int) (h : ∀ q p, s ≤ k * A q p) : s * ct O ≤ k * su fun q => su fun p => bi (O q p) * A q p := by
  unfold ct
  rw [← su_smul, ← su_smul]
  refine su_le fun q => ?_
  rw [← su_smul, ← su_smul]
  refine su_le fun p => ?_
  rw [Int.mul_left_comm, Int.mul_comm]
  exact bi_mul_le fun _ => h q p
end

/-! ## Edges near the corners -/
section
variable {n m : Nat} {J : Fin n → Nat} {I : Fin m → Nat} {Rb : Fin n → Fin n → Bool} {Ra : Fin m → Fin m → Bool}
/-- there is at most one edge between the first vertices of two groups -/
theorem one_corner (hb : Ord J Rb) (ha : Ord I Ra) (O : Fin n → Fin m → Bool) (c c' : Nat)
    (h : ∀ q p, O q p = true → lf Rb q = 0 ∧ lf Ra p = 0 ∧ J q = c ∧ I p = c') : ct O ≤ 1 := by
  have one : ∀ {k : Nat} {N : Fin k → Nat} {R : Fin k → Fin k → Bool} (_ : Ord N R) (c : Nat), (su fun q => bi (decide (lf R q = 0) && Nat.beq (N q) c)) ≤ 1 := fun {_ N R} o c => by
    have := o.few (fun q => decide (lf R q = 0) && Nat.beq (N q) c) c (fun q r => Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.1 r).2) (k := 1) (K := 1) (by decide) (by decide) fun q r => by
      have := of_decide_eq_true (Bool.and_eq_true_iff.1 r).1
      omega
    omega
  have h1 : ct O ≤ su fun q => su fun p => bi (decide (lf Rb q = 0) && Nat.beq (J q) c) * bi (decide (lf Ra p = 0) && Nat.beq (I p) c') := by
    refine su_le fun q => su_le fun p => ?_
    rw [← bi_and]
    refine bi_le fun r => ?_
    obtain ⟨r1, r2, r3, r4⟩ := h q p r
    rw [decide_eq_true r1, decide_eq_true r2, r3, r4, Nat.beq_refl, Nat.beq_refl]; rfl
  rw [su_mul] at h1
  have := Int.mul_le_mul (one hb c) (one ha c') (su_nonneg fun _ => bi_nonneg _) (by omega)
  omega
/-- there are few edges near the corners -/
theorem few_corner {J : Fin n → Nat} {I : Fin m → Nat} {Rb : Fin n → Fin n → Bool} {Ra : Fin m → Fin m → Bool} (hb : Ord J Rb) (ha : Ord I Ra) (hJ : ∀ w, J w < 3) (hI : ∀ w, I w < 3)
    {c c' : Int} (hc : 0 ≤ c) (hc' : 0 ≤ c') (O : Fin n → Fin m → Bool) (h : ∀ q p, O q p = true → lf Rb q ≤ c ∧ lf Ra p ≤ c') : ct O ≤ 3 * (2 * c + 1) * (3 * (2 * c' + 1)) := by
  have h1 : ct O ≤ su fun q => su fun p => bi (decide (lf Rb q ≤ c)) * bi (decide (lf Ra p ≤ c')) := by
    refine su_le fun q => su_le fun p => ?_
    rw [← bi_and]
    refine bi_le fun r => ?_
    obtain ⟨r1, r2⟩ := h q p r
    rw [decide_eq_true r1, decide_eq_true r2]; rfl
  rw [su_mul] at h1
  exact Int.le_trans h1 (Int.mul_le_mul (few_before hb hJ hc) (few_before ha hI hc') (su_nonneg fun _ => bi_nonneg _) (by omega))
end

/-! ## The wrong edges of a drawing -/
section
variable {m n : Nat} (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat)
/-- number of wrong edges between opposite groups -/
def MM : Int := su fun v => su fun s => bi (OP D sb sa v s)
variable {D sb sa}
/-- every wrong edge between opposite groups has one of the two types -/
theorem op_types (q : Fin n) (p : Fin m) : bi (OP D sb sa q p) = bi (OL (gb sb) (ga sa) (off D sb sa) q p) + bi (OR (gb sb) (ga sa) (off D sb sa) q p) := by
  unfold OP OL OR
  rw [bi_and, bi_and, bi_and, ← Int.mul_add]
  congr 1
  have := off_lt D sb sa q p
  rcases (by omega : off D sb sa q p = 0 ∨ off D sb sa q p = 1 ∨ off D sb sa q p = 2) with e | e | e <;> rw [e] <;> rfl
theorem ol_op (q : Fin n) (p : Fin m) (r : OL (gb sb) (ga sa) (off D sb sa) q p = true) : OP D sb sa q p = true := by
  unfold OL at r; unfold OP
  rw [Bool.and_eq_true, beq_iff] at r ⊢
  exact ⟨r.1, by rw [beq_iff.1 r.2]; rfl⟩
theorem or_op (q : Fin n) (p : Fin m) (r : OR (gb sb) (ga sa) (off D sb sa) q p = true) : OP D sb sa q p = true := by
  unfold OR at r; unfold OP
  rw [Bool.and_eq_true, beq_iff] at r ⊢
  exact ⟨r.1, by rw [beq_iff.1 r.2]; rfl⟩
theorem ct_types : ct (OL (gb sb) (ga sa) (off D sb sa)) + ct (OR (gb sb) (ga sa) (off D sb sa)) = MM D sb sa := by
  unfold ct MM
  rw [← su_add]
  refine su_congr fun q => ?_
  rw [← su_add]
  exact su_congr fun p => (op_types q p).symm
theorem dx_op {v w : Fin n} {s t : Fin m} (h : DX D sb sa v s w t = true) : OP D sb sa v s = true ∧ OP D sb sa w t = true ∧ gb sb v ≠ gb sb w ∧
    ¬(off D sb sa v s = 2 ∧ off D sb sa w t = 1 ∧ gb sb w = pl (gb sb v) 2) ∧ ¬(off D sb sa v s = 1 ∧ off D sb sa w t = 2 ∧ gb sb v = pl (gb sb w) 2) := by
  unfold DX dbX dbS at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at h
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
  refine ⟨?_, ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · unfold OP; rw [Bool.and_eq_true, Bool.not_eq_true']; exact h1
  · unfold OP; rw [Bool.and_eq_true, Bool.not_eq_true']; exact h2
  · rw [e, Nat.beq_refl] at h3; exact Bool.noConfusion h3
  · rw [e.1, e.2.1, e.2.2] at h4
    simp only [Nat.beq_refl] at h4
    rcases h4 with (g | g) | g <;> exact absurd g (by decide)
  · rw [e.1, e.2.1, ← e.2.2] at h5
    simp only [Nat.beq_refl] at h5
    rcases h5 with (g | g) | g <;> exact absurd g (by decide)
/-- every pair of wrong edges needs at most one correction term -/
theorem dx_le : Q4 (fun v w s t => bi (DX D sb sa v s w t)) ≤ MM D sb sa * MM D sb sa := by
  refine Int.le_trans ?_ (Int.le_of_eq (q4_pair fun v s => bi (OP D sb sa v s)))
  refine su_le fun v => su_le fun w => su_le fun s => su_le fun t => ?_
  show bi (DX D sb sa v s w t) ≤ bi (OP D sb sa v s) * bi (OP D sb sa w t)
  rw [← bi_and]
  exact bi_le fun r => by rw [(dx_op r).1, (dx_op r).2.1]; rfl
theorem dbB_true {jv is jw it f1 f4 : Nat} (h1 : dbS jv is f1 jw it f4 = true) (h2 : jv ≠ jw) (h3 : (f1 = 2 ∧ f4 = 1 ∧ jw = pl jv 2) ∨ (f1 = 1 ∧ f4 = 2 ∧ jv = pl jw 2)) : dbB jv is f1 jw it f4 = true := by
  unfold dbB dbX
  rw [h1, beq_ne h2]
  rcases h3 with ⟨rfl, rfl, r⟩ | ⟨rfl, rfl, r⟩
  · rw [show Nat.beq jw (pl jv 2) = true from beq_iff.2 r]; rfl
  · rw [show Nat.beq jv (pl jw 2) = true from beq_iff.2 r]
    cases Nat.beq jw (pl jv 2) <;> rfl
theorem dp_true {v w : Fin n} {s t : Fin m} (h1 : OP D sb sa v s = true) (h2 : OP D sb sa w t = true) (h : gb sb v ≠ gb sb w)
    (h3 : (off D sb sa v s = 2 ∧ off D sb sa w t = 1 ∧ gb sb w = pl (gb sb v) 2) ∨ (off D sb sa v s = 1 ∧ off D sb sa w t = 2 ∧ gb sb v = pl (gb sb w) 2)) : DP D sb sa v s w t = true := by
  unfold DP
  refine dbB_true ?_ h h3
  unfold OP at h1 h2; unfold dbS
  rw [h1, h2]; rfl
end
end BookCrossing.Stable
