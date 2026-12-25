import BookCrossing.Flag.Pointwise
import BookCrossing.Flag.Squares
import BookCrossing.Defs
/-! The lower bound with a large error term for vertices with equal positions or equal names. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

def tie (u v : Nat) : Int := if u = v then 1 else 0
theorem tie_bound (u v : Nat) : 0 ≤ tie u v ∧ tie u v ≤ 1 := by unfold tie; split <;> omega
theorem tie_ne {u v : Nat} (h : u ≠ v) : tie u v = 0 := by simp [tie, h]
theorem tie_eq {u v : Nat} (h : u = v) : tie u v = 1 := by simp [tie, h]

theorem cyc_iff (x y z : Nat) : cyc x y z = true ↔ (x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y) := by
  unfold cyc
  simp only [Bool.or_eq_true, Bool.and_eq_true, blt_eq, decide_eq_true_eq]
  omega
theorem t0_le (x y u v c d : Nat) (h1 : x ≠ u) (h2 : y ≠ v) (h3 : x ≠ y) (h4 : x ≠ v) (h5 : u ≠ y) (h6 : u ≠ v) :
    t0 x y u v c d ≤ if c = d ∧ Alternate x y u v then 1 else 0 := by
  by_cases h : c = d ∧ Alternate x y u v
  · rw [ite_eq_left h]; exact (t0_bound _ _ _ _ _ _).2
  · rw [ite_eq_right h]
    have : ((cyc x u y != cyc x v y) && Nat.beq c d) = false := by
      by_cases e : c = d
      · have ha : ¬ Alternate x y u v := fun ha => h ⟨e, ha⟩
        have : cyc x u y = cyc x v y := by
          rw [Bool.eq_iff_iff, cyc_iff, cyc_iff]
          unfold Alternate at ha
          omega
        rw [this]; simp
      · have : Nat.beq c d = false := by
          cases hb : Nat.beq c d
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true hb) e
        rw [this, Bool.and_false]
    unfold t0
    rw [this]; simp

section
variable {ι κ : Type} (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat)
/-- the edges `i0 j0` and `i1 j1` are on the same page and cross -/
def K (i0 i1 : ι) (j0 j1 : κ) : Int := if c i0 j0 = c i1 j1 ∧ Alternate (x i0) (y j0) (x i1) (y j1) then 1 else 0
theorem K_bound (i0 i1 : ι) (j0 j1 : κ) : 0 ≤ K x y c i0 i1 j0 j1 ∧ K x y c i0 i1 j0 j1 ≤ 1 := by unfold K; split <;> omega
def dl {α : Type} (p : α → Nat) (a b d : α) : Int := tie (p a) (p b) + tie (p a) (p d) + tie (p b) (p d)
/-- three different positions -/
def Dst {α : Type} (p : α → Nat) (a b d : α) : Prop := p a ≠ p b ∧ p a ≠ p d ∧ p b ≠ p d
theorem dl_nonneg {α : Type} (p : α → Nat) (a b d : α) : 0 ≤ dl p a b d := by
  have h1 := tie_bound (p a) (p b)
  have h2 := tie_bound (p a) (p d)
  have h3 := tie_bound (p b) (p d)
  unfold dl; omega
theorem dl_pos {α : Type} (p : α → Nat) (a b d : α) (h : ¬ Dst p a b d) : 1 ≤ dl p a b d := by
  have h1 := tie_bound (p a) (p b)
  have h2 := tie_bound (p a) (p d)
  have h3 := tie_bound (p b) (p d)
  unfold dl
  by_cases e1 : p a = p b
  · rw [tie_eq e1]; omega
  · by_cases e2 : p a = p d
    · rw [tie_eq e2]; omega
    · by_cases e3 : p b = p d
      · rw [tie_eq e3]; omega
      · exact absurd ⟨e1, e2, e3⟩ h
/-- `G` with the crossings instead of `T0` and with an error term -/
def G' (i0 i1 i2 : ι) (j0 j1 j2 : κ) : Int :=
  (cA : Int) * K x y c i0 i1 j0 j1 - cB - T1 x y c i0 i1 i2 j0 j1 j2 - T2 x y c i0 i1 i2 j0 j1 j2 - T3 x y c i0 i1 i2 j0 j1 j2 + 1000000000000 * (dl x i0 i1 i2 + dl y j0 j1 j2)

variable (hxy : ∀ i j, x i ≠ y j)
include hxy
theorem T0_le_K (i0 i1 i2 : ι) (j0 j1 j2 : κ) : T0 x y c i0 i1 j0 j1 ≤ K x y c i0 i1 j0 j1 + (dl x i0 i1 i2 + dl y j0 j1 j2) := by
  have hK := K_bound x y c i0 i1 j0 j1
  have h1 := dl_nonneg x i0 i1 i2
  have h2 := dl_nonneg y j0 j1 j2
  have h0 : T0 x y c i0 i1 j0 j1 ≤ 1 := (t0_bound _ _ _ _ _ _).2
  by_cases hi : Dst x i0 i1 i2
  · by_cases hj : Dst y j0 j1 j2
    · have := t0_le (x i0) (y j0) (x i1) (y j1) (c i0 j0) (c i1 j1) hi.1 hj.1 (hxy _ _) (hxy _ _) (hxy _ _) (hxy _ _)
      have : T0 x y c i0 i1 j0 j1 ≤ K x y c i0 i1 j0 j1 := this
      omega
    · have := dl_pos y j0 j1 j2 hj; omega
  · have := dl_pos x i0 i1 i2 hi; omega
theorem G_le (i0 i1 i2 : ι) (j0 j1 j2 : κ) : G x y c i0 i1 i2 j0 j1 j2 ≤ G' x y c i0 i1 i2 j0 j1 j2 := by
  have h := T0_le_K x y c hxy i0 i1 i2 j0 j1 j2
  have h1 := dl_nonneg x i0 i1 i2
  have h2 := dl_nonneg y j0 j1 j2
  have eA : (cA : Int) = 59652324 := rfl
  unfold G G'
  rw [eA]; omega
omit hxy in
theorem G'_tie (i0 i1 i2 : ι) (j0 j1 j2 : κ) (h : ¬ Dst x i0 i1 i2 ∨ ¬ Dst y j0 j1 j2) : 0 ≤ G' x y c i0 i1 i2 j0 j1 j2 := by
  have h1 := dl_nonneg x i0 i1 i2
  have h2 := dl_nonneg y j0 j1 j2
  have h3 : 1 ≤ dl x i0 i1 i2 + dl y j0 j1 j2 := by
    rcases h with h | h
    · have := dl_pos x i0 i1 i2 h; omega
    · have := dl_pos y j0 j1 j2 h; omega
  have hG := G_bound x y c i0 i1 i2 j0 j1 j2
  have hK := K_bound x y c i0 i1 j0 j1
  have h0 := t0_bound (x i0) (y j0) (x i1) (y j1) (c i0 j0) (c i1 j1)
  have h0' : 0 ≤ T0 x y c i0 i1 j0 j1 ∧ T0 x y c i0 i1 j0 j1 ≤ 1 := h0
  have eA : (cA : Int) = 59652324 := rfl
  unfold G at hG
  unfold G'
  rw [eA] at hG ⊢; omega
omit hxy in
theorem Dst_perm {α : Type} (p : α → Nat) {a b d : α} (h : ¬ Dst p a b d) : ¬ Dst p a d b ∧ ¬ Dst p b a d ∧ ¬ Dst p b d a ∧ ¬ Dst p d a b ∧ ¬ Dst p d b a := by
  unfold Dst at *; omega
omit hxy in
theorem sym3_nonneg {α : Type} (f : α → α → α → Int) (P : α → α → α → Prop) (a b d : α) (hP : P a b d ∧ P a d b ∧ P b a d ∧ P b d a ∧ P d a b ∧ P d b a) (h : ∀ u v w, P u v w → 0 ≤ f u v w) :
    0 ≤ sym3 f a b d := by
  have h1 := h _ _ _ hP.1
  have h2 := h _ _ _ hP.2.1
  have h3 := h _ _ _ hP.2.2.1
  have h4 := h _ _ _ hP.2.2.2.1
  have h5 := h _ _ _ hP.2.2.2.2.1
  have h6 := h _ _ _ hP.2.2.2.2.2
  simp only [sym3]; omega
omit hxy in
theorem sym3_mono {α : Type} {f g : α → α → α → Int} (h : ∀ u v w, f u v w ≤ g u v w) (a b d : α) : sym3 f a b d ≤ sym3 g a b d := by
  have h1 := h a b d
  have h2 := h a d b
  have h3 := h b a d
  have h4 := h b d a
  have h5 := h d a b
  have h6 := h d b a
  simp only [sym3]; omega

/-- the pointwise inequality for all vertices -/
theorem sym_nonneg (hc : ∀ i j, c i j < 3) (i0 i1 i2 : ι) (j0 j1 j2 : κ) : 0 ≤ sym3 (fun i0 i1 i2 => sym3 (G' x y c i0 i1 i2) j0 j1 j2) i0 i1 i2 := by
  by_cases hi : Dst x i0 i1 i2
  · by_cases hj : Dst y j0 j1 j2
    · have h := H_nonneg x y c hc i0 i1 i2 j0 j1 j2 hi.1.symm ⟨hi.2.1.symm, hi.2.2.symm⟩ ⟨(hxy _ _).symm, (hxy _ _).symm, (hxy _ _).symm⟩
        ⟨(hxy _ _).symm, (hxy _ _).symm, (hxy _ _).symm, hj.1.symm⟩ ⟨(hxy _ _).symm, (hxy _ _).symm, (hxy _ _).symm, hj.2.1.symm, hj.2.2.symm⟩
      have h' := sym3_mono (fun i0 i1 i2 => sym3_mono (G_le x y c hxy i0 i1 i2) j0 j1 j2) i0 i1 i2
      exact Int.le_trans h h'
    · have p := Dst_perm y hj
      apply sym3_nonneg _ (fun _ _ _ => True) i0 i1 i2 (by simp)
      intro k0 k1 k2 _
      exact sym3_nonneg _ (fun u v w => ¬ Dst y u v w) j0 j1 j2 ⟨hj, p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩ fun l0 l1 l2 h => G'_tie x y c _ _ _ _ _ _ (Or.inr h)
  · have p := Dst_perm x hi
    apply sym3_nonneg _ (fun u v w => ¬ Dst x u v w) i0 i1 i2 ⟨hi, p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
    intro k0 k1 k2 hk
    exact sym3_nonneg _ (fun _ _ _ => True) j0 j1 j2 (by simp) fun l0 l1 l2 _ => G'_tie x y c _ _ _ _ _ _ (Or.inl hk)
end

/-! ## Summation -/
section
variable {ι κ : Type} (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (I : List ι) (J : List κ)
/-- twice the number of crossings, also between edges with a common vertex -/
def KS : Int := lsum (fun i0 => lsum (fun i1 => lsum (fun j0 => lsum (fun j1 => K x y c i0 i1 j0 j1) J) J) I) I
/-- number of pairs with the same position -/
def ties {α : Type} (p : α → Nat) (L : List α) : Int := lsum (fun a => lsum (fun b => tie (p a) (p b)) L) L

theorem S3_two {α : Type} (L : List α) (F : α → α → Int) : S3 L (fun a b _ => F a b) = L.length * lsum (fun a => lsum (F a) L) L := by
  simp only [S3, lsum_const]
  rw [lsum_ext (fun a => lsum_smul_right (L.length : Int) (F a) L), lsum_smul_right, Int.mul_comm]
theorem K_sum : S3 I (fun i0 i1 _ => S3 J fun j0 j1 _ => K x y c i0 i1 j0 j1) = I.length * J.length * KS x y c I J := by
  rw [S3_ext I fun i0 i1 _ => S3_two J fun j0 j1 => K x y c i0 i1 j0 j1, S3_two I fun i0 i1 => (J.length : Int) * lsum (fun j0 => lsum (fun j1 => K x y c i0 i1 j0 j1) J) J]
  unfold KS
  rw [lsum_ext (fun i0 => lsum_smul (J.length : Int) (fun i1 => lsum (fun j0 => lsum (fun j1 => K x y c i0 i1 j0 j1) J) J) I), lsum_smul, Int.mul_assoc]
theorem dl_sum {α : Type} (p : α → Nat) (L : List α) : S3 L (dl p) = 3 * (L.length * ties p L) := by
  have h1 : S3 L (fun a b _ => tie (p a) (p b)) = L.length * ties p L := S3_two L fun a b => tie (p a) (p b)
  have h2 : S3 L (fun a _ d => tie (p a) (p d)) = L.length * ties p L := (S3_swap23 L fun a b _ => tie (p a) (p b)).trans h1
  have h3 : S3 L (fun _ b d => tie (p b) (p d)) = L.length * ties p L := (S3_swap12 L fun a _ d => tie (p a) (p d)).trans h2
  show S3 L (fun a b d => tie (p a) (p b) + tie (p a) (p d) + tie (p b) (p d)) = _
  rw [S3_add L (fun a b d => tie (p a) (p b) + tie (p a) (p d)) (fun a b d => tie (p b) (p d)), S3_add L (fun a b d => tie (p a) (p b)) (fun a b d => tie (p a) (p d)), h1, h2, h3]
  omega

/-- The lower bound for the vertices in the lists `I` and `J`, with an error term for equal positions. -/
theorem crude (hxy : ∀ i j, x i ≠ y j) (hc : ∀ i j, c i j < 3) :
    (cB : Int) * ((I.length * I.length * I.length) * (J.length * J.length * J.length)) ≤ cA * (I.length * J.length * KS x y c I J)
      + 1000000000000 * (3 * (I.length * ties x I) * (J.length * J.length * J.length) + 3 * (J.length * ties y J) * (I.length * I.length * I.length)) := by
  have h0 : 0 ≤ S3 I fun i0 i1 i2 => S3 J fun j0 j1 j2 => sym3 (fun i0 i1 i2 => sym3 (G' x y c i0 i1 i2) j0 j1 j2) i0 i1 i2 :=
    S3_nonneg I fun i0 i1 i2 => S3_nonneg J fun j0 j1 j2 => sym_nonneg x y c hxy hc i0 i1 i2 j0 j1 j2
  have h1 : (S3 I fun i0 i1 i2 => S3 J fun j0 j1 j2 => sym3 (fun i0 i1 i2 => sym3 (G' x y c i0 i1 i2) j0 j1 j2) i0 i1 i2) = 36 * S3 I fun i0 i1 i2 => S3 J (G' x y c i0 i1 i2) := by
    have e : ∀ i0 i1 i2, S3 J (fun j0 j1 j2 => sym3 (fun i0 i1 i2 => sym3 (G' x y c i0 i1 i2) j0 j1 j2) i0 i1 i2) = sym3 (fun i0 i1 i2 => 6 * S3 J (G' x y c i0 i1 i2)) i0 i1 i2 := by
      intro i0 i1 i2
      rw [S3_sym3_out J (fun i0 i1 i2 => sym3 (G' x y c i0 i1 i2))]
      exact sym3_ext (fun k0 k1 k2 => S3_sym3 J (G' x y c k0 k1 k2)) _ _ _
    rw [S3_ext I e]
    have := S3_sym3 I fun i0 i1 i2 => 6 * S3 J (G' x y c i0 i1 i2)
    rw [S3_smul] at this
    refine this.trans ?_
    omega
  have h2 : S3 I (fun i0 i1 i2 => S3 J (G' x y c i0 i1 i2)) = cA * (I.length * J.length * KS x y c I J) - cB * ((I.length * I.length * I.length) * (J.length * J.length * J.length))
      - S3 I (fun i0 i1 i2 => S3 J (T1 x y c i0 i1 i2)) - S3 I (fun i0 i1 i2 => S3 J (T2 x y c i0 i1 i2)) - S3 I (fun i0 i1 i2 => S3 J (T3 x y c i0 i1 i2))
      + 1000000000000 * (3 * (I.length * ties x I) * (J.length * J.length * J.length) + 3 * (J.length * ties y J) * (I.length * I.length * I.length)) := by
    have e : ∀ i0 i1 i2, S3 J (G' x y c i0 i1 i2) = cA * S3 J (fun j0 j1 _ => K x y c i0 i1 j0 j1) - cB * (J.length * J.length * J.length) - S3 J (T1 x y c i0 i1 i2) - S3 J (T2 x y c i0 i1 i2)
        - S3 J (T3 x y c i0 i1 i2) + 1000000000000 * (dl x i0 i1 i2 * (J.length * J.length * J.length) + 3 * (J.length * ties y J)) := by
      intro i0 i1 i2
      show S3 J (fun j0 j1 j2 => (cA : Int) * K x y c i0 i1 j0 j1 - cB - T1 x y c i0 i1 i2 j0 j1 j2 - T2 x y c i0 i1 i2 j0 j1 j2 - T3 x y c i0 i1 i2 j0 j1 j2
        + 1000000000000 * (dl x i0 i1 i2 + dl y j0 j1 j2)) = _
      rw [S3_add J (fun j0 j1 j2 => (cA : Int) * K x y c i0 i1 j0 j1 - cB - T1 x y c i0 i1 i2 j0 j1 j2 - T2 x y c i0 i1 i2 j0 j1 j2 - T3 x y c i0 i1 i2 j0 j1 j2) (fun j0 j1 j2 => 1000000000000 * (dl x i0 i1 i2 + dl y j0 j1 j2)),
        S3_sub J (fun j0 j1 j2 => (cA : Int) * K x y c i0 i1 j0 j1 - cB - T1 x y c i0 i1 i2 j0 j1 j2 - T2 x y c i0 i1 i2 j0 j1 j2) (T3 x y c i0 i1 i2),
        S3_sub J (fun j0 j1 j2 => (cA : Int) * K x y c i0 i1 j0 j1 - cB - T1 x y c i0 i1 i2 j0 j1 j2) (T2 x y c i0 i1 i2),
        S3_sub J (fun j0 j1 j2 => (cA : Int) * K x y c i0 i1 j0 j1 - cB) (T1 x y c i0 i1 i2), S3_sub J (fun j0 j1 j2 => (cA : Int) * K x y c i0 i1 j0 j1) (fun _ _ _ => (cB : Int)),
        S3_smul J (cA : Int) (fun j0 j1 _ => K x y c i0 i1 j0 j1), S3_const, S3_smul J 1000000000000 (fun j0 j1 j2 => dl x i0 i1 i2 + dl y j0 j1 j2),
        S3_add J (fun _ _ _ => dl x i0 i1 i2) (fun j0 j1 j2 => dl y j0 j1 j2), S3_const, dl_sum y J]
    rw [S3_ext I e, S3_add I (fun i0 i1 i2 => _ - _ - _ - _ - _) (fun i0 i1 i2 => 1000000000000 * _), S3_sub I (fun i0 i1 i2 => _ - _ - _ - _), S3_sub I (fun i0 i1 i2 => _ - _ - _), S3_sub I (fun i0 i1 i2 => _ - _),
      S3_sub I (fun i0 i1 i2 => (cA : Int) * _), S3_smul I (cA : Int), K_sum, S3_const, S3_smul I 1000000000000, S3_add I (fun i0 i1 i2 => dl x i0 i1 i2 * _), S3_const]
    have h3 : S3 I (fun i0 i1 i2 => dl x i0 i1 i2 * ((J.length : Int) * J.length * J.length)) = 3 * (I.length * ties x I) * (J.length * J.length * J.length) := by
      have := S3_smul I ((J.length : Int) * J.length * J.length) (dl x)
      rw [dl_sum] at this
      rw [Int.mul_comm (3 * _), ← this]
      exact S3_ext I fun a b d => Int.mul_comm _ _
    rw [h3]
    have h4 : (cB : Int) * (J.length * J.length * J.length) * (I.length * I.length * I.length) = cB * ((I.length * I.length * I.length) * (J.length * J.length * J.length)) := by
      rw [Int.mul_assoc, Int.mul_comm ((J.length : Int) * J.length * J.length)]
    rw [h4]
  have t1 := T1_nonneg x y c I J
  have t2 := T2_nonneg x y c I J
  have t3 := T3_nonneg x y c I J
  omega
end
end BookCrossing.Flag
