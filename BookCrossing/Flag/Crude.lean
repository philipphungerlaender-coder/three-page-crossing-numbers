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
def dl4 {α : Type} (p : α → Nat) (a b d e : α) : Int := dl p a b d + (tie (p a) (p e) + tie (p b) (p e) + tie (p d) (p e))
/-- three different positions -/
def Dst {α : Type} (p : α → Nat) (a b d : α) : Prop := p a ≠ p b ∧ p a ≠ p d ∧ p b ≠ p d
def Dst4 {α : Type} (p : α → Nat) (a b d e : α) : Prop := Dst p a b d ∧ p a ≠ p e ∧ p b ≠ p e ∧ p d ≠ p e
theorem dl_nonneg {α : Type} (p : α → Nat) (a b d : α) : 0 ≤ dl p a b d := by
  have h1 := tie_bound (p a) (p b)
  have h2 := tie_bound (p a) (p d)
  have h3 := tie_bound (p b) (p d)
  unfold dl; omega
theorem dl4_nonneg {α : Type} (p : α → Nat) (a b d e : α) : 0 ≤ dl4 p a b d e := by
  have h0 := dl_nonneg p a b d
  have h1 := tie_bound (p a) (p e)
  have h2 := tie_bound (p b) (p e)
  have h3 := tie_bound (p d) (p e)
  unfold dl4; omega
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
theorem dl4_pos {α : Type} (p : α → Nat) (a b d e : α) (h : ¬ Dst4 p a b d e) : 1 ≤ dl4 p a b d e := by
  have h0 := dl_nonneg p a b d
  have h1 := tie_bound (p a) (p e)
  have h2 := tie_bound (p b) (p e)
  have h3 := tie_bound (p d) (p e)
  unfold dl4
  by_cases e0 : Dst p a b d
  · by_cases e1 : p a = p e
    · rw [tie_eq e1]; omega
    · by_cases e2 : p b = p e
      · rw [tie_eq e2]; omega
      · by_cases e3 : p d = p e
        · rw [tie_eq e3]; omega
        · exact absurd ⟨e0, e1, e2, e3⟩ h
  · have := dl_pos p a b d e0; omega
/-- `G` with the crossings instead of `T0` and with an error term -/
def G' (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) : Int :=
  ((cA : Int) * K x y c i0 i1 j0 j1 + cP * Pa c i0 j0 j1 - cQ * Pp c i0 i1 j0 j1 j2 j3) - cB - bs (fun w => bs fun o => T1 x y c w o i0 i1 i2 j0 j1 j2 j3) - bs (fun o => T2 x y c o i0 i1 i2 j0 j1 j2 j3)
    - bs (fun o => T3 x y c o i0 i1 i2 j0 j1 j2 j3) + 1000000000000 * (dl x i0 i1 i2 + dl4 y j0 j1 j2 j3)

variable (hxy : ∀ i j, x i ≠ y j)
include hxy
theorem T0_le_K (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) : T0 x y c i0 i1 j0 j1 ≤ K x y c i0 i1 j0 j1 + (dl x i0 i1 i2 + dl4 y j0 j1 j2 j3) := by
  have hK := K_bound x y c i0 i1 j0 j1
  have h1 := dl_nonneg x i0 i1 i2
  have h2 := dl4_nonneg y j0 j1 j2 j3
  have h0 : T0 x y c i0 i1 j0 j1 ≤ 1 := (t0_bound _ _ _ _ _ _).2
  by_cases hi : Dst x i0 i1 i2
  · by_cases hj : Dst4 y j0 j1 j2 j3
    · have : T0 x y c i0 i1 j0 j1 ≤ K x y c i0 i1 j0 j1 := t0_le (x i0) (y j0) (x i1) (y j1) (c i0 j0) (c i1 j1) hi.1 hj.1.1 (hxy _ _) (hxy _ _) (hxy _ _) (hxy _ _)
      omega
    · have := dl4_pos y j0 j1 j2 j3 hj; omega
  · have := dl_pos x i0 i1 i2 hi; omega
theorem G_le (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) : G x y c i0 i1 i2 j0 j1 j2 j3 ≤ G' x y c i0 i1 i2 j0 j1 j2 j3 := by
  have h := T0_le_K x y c hxy i0 i1 i2 j0 j1 j2 j3
  have h1 := dl_nonneg x i0 i1 i2
  have h2 := dl4_nonneg y j0 j1 j2 j3
  have eA := cAB.1
  have h3 : (cA : Int) * T0 x y c i0 i1 j0 j1 ≤ cA * (K x y c i0 i1 j0 j1 + (dl x i0 i1 i2 + dl4 y j0 j1 j2 j3)) := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg _)
  have h4 : (cA : Int) * (dl x i0 i1 i2 + dl4 y j0 j1 j2 j3) ≤ 1000000000000 * (dl x i0 i1 i2 + dl4 y j0 j1 j2 j3) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  rw [Int.mul_add] at h3
  unfold G E0 G'
  omega
omit hxy in
theorem G'_tie (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) (h : ¬ Dst x i0 i1 i2 ∨ ¬ Dst4 y j0 j1 j2 j3) : 0 ≤ G' x y c i0 i1 i2 j0 j1 j2 j3 := by
  have h1 := dl_nonneg x i0 i1 i2
  have h2 := dl4_nonneg y j0 j1 j2 j3
  have h3 : 1 ≤ dl x i0 i1 i2 + dl4 y j0 j1 j2 j3 := by
    rcases h with h | h
    · have := dl_pos x i0 i1 i2 h; omega
    · have := dl4_pos y j0 j1 j2 j3 h; omega
  have hG := G_bound x y c i0 i1 i2 j0 j1 j2 j3
  have hK := K_bound x y c i0 i1 j0 j1
  have h0' : 0 ≤ T0 x y c i0 i1 j0 j1 ∧ T0 x y c i0 i1 j0 j1 ≤ 1 := t0_bound (x i0) (y j0) (x i1) (y j1) (c i0 j0) (c i1 j1)
  have eA := cAB.1
  have k1 : (cA : Int) * T0 x y c i0 i1 j0 j1 ≤ cA := by
    rcases (by omega : T0 x y c i0 i1 j0 j1 = 0 ∨ T0 x y c i0 i1 j0 j1 = 1) with e | e <;> rw [e] <;> omega
  have k2 : 0 ≤ (cA : Int) * K x y c i0 i1 j0 j1 := Int.mul_nonneg (Int.natCast_nonneg _) hK.1
  unfold G E0 at hG
  unfold G'
  omega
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
/-- four vertices with a coincidence, in any order -/
theorem sym4_nonneg {α : Type} (p : α → Nat) (f : α → α → α → α → Int) (a b d e : α) (hd : ¬ Dst4 p a b d e) (h : ∀ u v w z, ¬ Dst4 p u v w z → 0 ≤ f u v w z) : 0 ≤ sym4 f a b d e := by
  have key : ∀ u v w z, (Dst4 p u v w z → Dst4 p a b d e) → 0 ≤ sym3 (f u) v w z := by
    intro u v w z hu
    refine sym3_nonneg (f u) (fun v' w' z' => ¬ Dst4 p u v' w' z') v w z ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ fun v' w' z' h' => h u v' w' z' h' <;>
      · intro k; refine hd (hu ?_); unfold Dst4 Dst at *; omega
  have k1 := key a b d e id
  have k2 := key b a d e fun k => by unfold Dst4 Dst at *; omega
  have k3 := key d a b e fun k => by unfold Dst4 Dst at *; omega
  have k4 := key e a b d fun k => by unfold Dst4 Dst at *; omega
  simp only [sym4]; omega
omit hxy in
theorem sym4_nonneg' {α : Type} (f : α → α → α → α → Int) (a b d e : α) (h : ∀ u v w z, 0 ≤ f u v w z) : 0 ≤ sym4 f a b d e := by
  have key : ∀ u v w z, 0 ≤ sym3 (f u) v w z := fun u v w z => sym3_nonneg (f u) (fun _ _ _ => True) v w z (by simp) fun v' w' z' _ => h u v' w' z'
  have k1 := key a b d e
  have k2 := key b a d e
  have k3 := key d a b e
  have k4 := key e a b d
  simp only [sym4]; omega
omit hxy in
theorem sym3_mono {α : Type} {f g : α → α → α → Int} (h : ∀ u v w, f u v w ≤ g u v w) (a b d : α) : sym3 f a b d ≤ sym3 g a b d := by
  have h1 := h a b d
  have h2 := h a d b
  have h3 := h b a d
  have h4 := h b d a
  have h5 := h d a b
  have h6 := h d b a
  simp only [sym3]; omega
omit hxy in
theorem sym4_mono {α : Type} {f g : α → α → α → α → Int} (h : ∀ u v w z, f u v w z ≤ g u v w z) (a b d e : α) : sym4 f a b d e ≤ sym4 g a b d e := by
  have h1 := sym3_mono (h a) b d e
  have h2 := sym3_mono (h b) a d e
  have h3 := sym3_mono (h d) a b e
  have h4 := sym3_mono (h e) a b d
  simp only [sym4]; omega

/-- the pointwise inequality for all vertices -/
theorem sym_nonneg (hc : ∀ i j, c i j < 3) (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) : 0 ≤ sym3 (fun i0 i1 i2 => sym4 (G' x y c i0 i1 i2) j0 j1 j2 j3) i0 i1 i2 := by
  by_cases hi : Dst x i0 i1 i2
  · by_cases hj : Dst4 y j0 j1 j2 j3
    · have h := H_nonneg x y c hc hxy i0 i1 i2 j0 j1 j2 j3 hi.1.symm ⟨hi.2.1.symm, hi.2.2.symm⟩ hj.1.1.symm ⟨hj.1.2.1.symm, hj.1.2.2.symm⟩ ⟨hj.2.1.symm, hj.2.2.1.symm, hj.2.2.2.symm⟩
      have h' := sym3_mono (fun i0 i1 i2 => sym4_mono (G_le x y c hxy i0 i1 i2) j0 j1 j2 j3) i0 i1 i2
      exact Int.le_trans h h'
    · apply sym3_nonneg _ (fun _ _ _ => True) i0 i1 i2 (by simp)
      intro k0 k1 k2 _
      exact sym4_nonneg y _ j0 j1 j2 j3 hj fun l0 l1 l2 l3 h => G'_tie x y c _ _ _ _ _ _ _ (Or.inr h)
  · have p := Dst_perm x hi
    apply sym3_nonneg _ (fun u v w => ¬ Dst x u v w) i0 i1 i2 ⟨hi, p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
    intro k0 k1 k2 hk
    exact sym4_nonneg' _ j0 j1 j2 j3 fun l0 l1 l2 l3 => G'_tie x y c _ _ _ _ _ _ _ (Or.inl hk)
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
theorem S4_two {α : Type} (L : List α) (F : α → α → Int) : S4 L (fun a b _ _ => F a b) = L.length * L.length * lsum (fun a => lsum (F a) L) L := by
  simp only [S4, S3, lsum_const]
  rw [lsum_ext (fun a => lsum_ext (fun b => Int.mul_assoc _ _ _) L), lsum_ext (fun a => lsum_smul_right ((L.length : Int) * L.length) (F a) L), lsum_smul_right, Int.mul_comm]
theorem K_sum : S3 I (fun i0 i1 _ => S4 J fun j0 j1 _ _ => K x y c i0 i1 j0 j1) = I.length * (J.length * J.length) * KS x y c I J := by
  rw [S3_ext I fun i0 i1 _ => S4_two J fun j0 j1 => K x y c i0 i1 j0 j1, S3_two I fun i0 i1 => (J.length : Int) * J.length * lsum (fun j0 => lsum (fun j1 => K x y c i0 i1 j0 j1) J) J]
  unfold KS
  rw [lsum_ext (fun i0 => lsum_smul ((J.length : Int) * J.length) (fun i1 => lsum (fun j0 => lsum (fun j1 => K x y c i0 i1 j0 j1) J) J) I), lsum_smul]
  exact (Int.mul_assoc _ _ _).symm
/-- number of pairs of edges on the same page at the vertices of the first part, ordered and with equal edges -/
def SA : Int := lsum (fun i => lsum (fun j => lsum (fun j' => Pa c i j j') J) J) I
/-- the same for the second part -/
def SB : Int := lsum (fun i => lsum (fun i' => lsum (fun j => Pb c i i' j) J) I) I
theorem S3_one {α : Type} (L : List α) (F : α → Int) : S3 L (fun a _ _ => F a) = L.length * L.length * lsum F L := by
  simp only [S3, lsum_const]
  rw [lsum_ext (fun a => Int.mul_assoc _ _ _), lsum_smul_right, Int.mul_comm]
theorem Pa_sum : S3 I (fun i0 _ _ => S4 J fun j0 j1 _ _ => Pa c i0 j0 j1) = I.length * I.length * (J.length * J.length) * SA c I J := by
  rw [S3_ext I fun i0 _ _ => S4_two J fun j0 j1 => Pa c i0 j0 j1, S3_smul, S3_one I fun i0 => lsum (fun j => lsum (Pa c i0 j) J) J]
  show (J.length : Int) * J.length * (I.length * I.length * SA c I J) = _
  rw [← Int.mul_assoc, Int.mul_comm ((J.length : Int) * J.length)]
theorem Pp_sum : S3 I (fun i0 i1 _ => S4 J fun j0 j1 j2 j3 => Pp c i0 i1 j0 j1 j2 j3) = I.length * (SA c I J * SA c I J) := by
  have h4 : ∀ i0 i1, S4 J (fun j0 j1 j2 j3 => Pp c i0 i1 j0 j1 j2 j3) = lsum (fun j => lsum (Pa c i0 j) J) J * lsum (fun j => lsum (Pa c i1 j) J) J := by
    intro i0 i1
    show lsum (fun j0 => lsum (fun j1 => lsum (fun j2 => lsum (fun j3 => Pa c i0 j0 j1 * Pa c i1 j2 j3) J) J) J) J = _
    rw [lsum_ext fun j0 => lsum_ext (fun j1 => (lsum_ext (fun j2 => lsum_smul (Pa c i0 j0 j1) (Pa c i1 j2) J) J).trans (lsum_smul (Pa c i0 j0 j1) (fun j2 => lsum (Pa c i1 j2) J) J)) J,
      lsum_ext fun j0 => lsum_smul_right (lsum (fun j => lsum (Pa c i1 j) J) J) (Pa c i0 j0) J, lsum_smul_right]
  have h3 := S3_two I fun i0 i1 => lsum (fun j => lsum (Pa c i0 j) J) J * lsum (fun j => lsum (Pa c i1 j) J) J
  rw [lsum_ext fun i0 => lsum_smul (lsum (fun j => lsum (Pa c i0 j) J) J) (fun i1 => lsum (fun j => lsum (Pa c i1 j) J) J) I, lsum_smul_right] at h3
  exact (S3_ext I fun i0 i1 _ => h4 i0 i1).trans h3
theorem dl_sum {α : Type} (p : α → Nat) (L : List α) : S3 L (dl p) = 3 * (L.length * ties p L) := by
  have h1 : S3 L (fun a b _ => tie (p a) (p b)) = L.length * ties p L := S3_two L fun a b => tie (p a) (p b)
  have h2 : S3 L (fun a _ d => tie (p a) (p d)) = L.length * ties p L := (S3_swap23 L fun a b _ => tie (p a) (p b)).trans h1
  have h3 : S3 L (fun _ b d => tie (p b) (p d)) = L.length * ties p L := (S3_swap12 L fun a _ d => tie (p a) (p d)).trans h2
  show S3 L (fun a b d => tie (p a) (p b) + tie (p a) (p d) + tie (p b) (p d)) = _
  rw [S3_add L (fun a b d => tie (p a) (p b) + tie (p a) (p d)) (fun a b d => tie (p b) (p d)), S3_add L (fun a b d => tie (p a) (p b)) (fun a b d => tie (p a) (p d)), h1, h2, h3]
  omega
theorem dl4_sum {α : Type} (p : α → Nat) (L : List α) : S4 L (dl4 p) = 6 * (L.length * L.length * ties p L) := by
  have h1 : S4 L (fun a b _ _ => tie (p a) (p b)) = L.length * L.length * ties p L := S4_two L fun a b => tie (p a) (p b)
  have h2 : S4 L (fun a _ d _ => tie (p a) (p d)) = L.length * L.length * ties p L := (S4_swap23 L fun a b _ _ => tie (p a) (p b)).trans h1
  have h3 : S4 L (fun _ b d _ => tie (p b) (p d)) = L.length * L.length * ties p L := (S4_swap12 L fun a _ d _ => tie (p a) (p d)).trans h2
  have h4 : S4 L (fun a _ _ e => tie (p a) (p e)) = L.length * L.length * ties p L := (S4_swap34 L fun a _ d _ => tie (p a) (p d)).trans h2
  have h5 : S4 L (fun _ b _ e => tie (p b) (p e)) = L.length * L.length * ties p L := (S4_swap12 L fun a _ _ e => tie (p a) (p e)).trans h4
  have h6 : S4 L (fun _ _ d e => tie (p d) (p e)) = L.length * L.length * ties p L := (S4_swap23 L fun _ b _ e => tie (p b) (p e)).trans h5
  show S4 L (fun a b d e => tie (p a) (p b) + tie (p a) (p d) + tie (p b) (p d) + (tie (p a) (p e) + tie (p b) (p e) + tie (p d) (p e))) = _
  rw [S4_add L (fun a b d e => tie (p a) (p b) + tie (p a) (p d) + tie (p b) (p d)) (fun a b d e => tie (p a) (p e) + tie (p b) (p e) + tie (p d) (p e)),
    S4_add L (fun a b d e => tie (p a) (p b) + tie (p a) (p d)) (fun a b d e => tie (p b) (p d)), S4_add L (fun a b d e => tie (p a) (p b)) (fun a b d e => tie (p a) (p d)),
    S4_add L (fun a b d e => tie (p a) (p e) + tie (p b) (p e)) (fun a b d e => tie (p d) (p e)), S4_add L (fun a b d e => tie (p a) (p e)) (fun a b d e => tie (p b) (p e)), h1, h2, h3, h4, h5, h6]
  omega
theorem S3_bs {α : Type} (L : List α) (F : Bool → α → α → α → Int) : S3 L (fun a b c => bs fun o => F o a b c) = bs fun o => S3 L (F o) := by simp only [bs, S3_add]
theorem S4_bs {α : Type} (L : List α) (F : Bool → α → α → α → α → Int) : S4 L (fun a b c d => bs fun o => F o a b c d) = bs fun o => S4 L (F o) := by simp only [bs, S4_add]
theorem bs_nonneg {f : Bool → Int} (h : ∀ b, 0 ≤ f b) : 0 ≤ bs f := Int.add_nonneg (h false) (h true)

/-- The lower bound for the vertices in the lists `I` and `J`, with an error term for equal positions. -/
theorem crude (hxy : ∀ i j, x i ≠ y j) (hc : ∀ i j, c i j < 3) :
    (cB : Int) * ((I.length * I.length * I.length) * (J.length * J.length * J.length * J.length)) + cQ * (I.length * (SA c I J * SA c I J)) ≤
      cA * (I.length * (J.length * J.length) * KS x y c I J) + cP * (I.length * I.length * (J.length * J.length) * SA c I J)
      + 1000000000000 * (3 * (I.length * ties x I) * (J.length * J.length * J.length * J.length) + 6 * (J.length * J.length * ties y J) * (I.length * I.length * I.length)) := by
  have h0 : 0 ≤ S3 I fun i0 i1 i2 => S4 J fun j0 j1 j2 j3 => sym3 (fun i0 i1 i2 => sym4 (G' x y c i0 i1 i2) j0 j1 j2 j3) i0 i1 i2 :=
    S3_nonneg I fun i0 i1 i2 => S4_nonneg J fun j0 j1 j2 j3 => sym_nonneg x y c hxy hc i0 i1 i2 j0 j1 j2 j3
  have h1 : (S3 I fun i0 i1 i2 => S4 J fun j0 j1 j2 j3 => sym3 (fun i0 i1 i2 => sym4 (G' x y c i0 i1 i2) j0 j1 j2 j3) i0 i1 i2) = 144 * S3 I fun i0 i1 i2 => S4 J (G' x y c i0 i1 i2) := by
    have e : ∀ i0 i1 i2, S4 J (fun j0 j1 j2 j3 => sym3 (fun i0 i1 i2 => sym4 (G' x y c i0 i1 i2) j0 j1 j2 j3) i0 i1 i2) = sym3 (fun i0 i1 i2 => 24 * S4 J (G' x y c i0 i1 i2)) i0 i1 i2 := by
      intro i0 i1 i2
      rw [S4_sym3_out J (fun i0 i1 i2 => sym4 (G' x y c i0 i1 i2))]
      exact sym3_ext (fun k0 k1 k2 => S4_sym4 J (G' x y c k0 k1 k2)) _ _ _
    rw [S3_ext I e]
    have := S3_sym3 I fun i0 i1 i2 => 24 * S4 J (G' x y c i0 i1 i2)
    rw [S3_smul] at this
    refine this.trans ?_
    omega
  have h2 : S3 I (fun i0 i1 i2 => S4 J (G' x y c i0 i1 i2)) = cA * (I.length * (J.length * J.length) * KS x y c I J) + cP * (I.length * I.length * (J.length * J.length) * SA c I J)
      - cQ * (I.length * (SA c I J * SA c I J)) - cB * ((I.length * I.length * I.length) * (J.length * J.length * J.length * J.length))
      - bs (fun w => bs fun o => S3 I fun i0 i1 i2 => S4 J (T1 x y c w o i0 i1 i2)) - bs (fun o => S3 I fun i0 i1 i2 => S4 J (T2 x y c o i0 i1 i2)) - bs (fun o => S3 I fun i0 i1 i2 => S4 J (T3 x y c o i0 i1 i2))
      + 1000000000000 * (3 * (I.length * ties x I) * (J.length * J.length * J.length * J.length) + 6 * (J.length * J.length * ties y J) * (I.length * I.length * I.length)) := by
    have e : ∀ i0 i1 i2, S4 J (G' x y c i0 i1 i2) = cA * S4 J (fun j0 j1 _ _ => K x y c i0 i1 j0 j1) + cP * S4 J (fun j0 j1 _ _ => Pa c i0 j0 j1) - cQ * S4 J (Pp c i0 i1) - cB * (J.length * J.length * J.length * J.length) - bs (fun w => bs fun o => S4 J (T1 x y c w o i0 i1 i2))
        - bs (fun o => S4 J (T2 x y c o i0 i1 i2)) - bs (fun o => S4 J (T3 x y c o i0 i1 i2)) + 1000000000000 * (dl x i0 i1 i2 * (J.length * J.length * J.length * J.length) + 6 * (J.length * J.length * ties y J)) := by
      intro i0 i1 i2
      have q1 : S4 J (fun j0 j1 j2 j3 => bs fun w => bs fun o => T1 x y c w o i0 i1 i2 j0 j1 j2 j3) = bs (fun w => bs fun o => S4 J (T1 x y c w o i0 i1 i2)) := by
        rw [S4_bs J fun w j0 j1 j2 j3 => bs fun o => T1 x y c w o i0 i1 i2 j0 j1 j2 j3]
        exact bs_ext fun w => S4_bs J fun o => T1 x y c w o i0 i1 i2
      show S4 J (fun j0 j1 j2 j3 => ((cA : Int) * K x y c i0 i1 j0 j1 + cP * Pa c i0 j0 j1 - cQ * Pp c i0 i1 j0 j1 j2 j3) - cB - bs (fun w => bs fun o => T1 x y c w o i0 i1 i2 j0 j1 j2 j3) - bs (fun o => T2 x y c o i0 i1 i2 j0 j1 j2 j3)
        - bs (fun o => T3 x y c o i0 i1 i2 j0 j1 j2 j3) + 1000000000000 * (dl x i0 i1 i2 + dl4 y j0 j1 j2 j3)) = _
      rw [S4_add J (fun j0 j1 j2 j3 => _ - _ - _ - _ - _) (fun j0 j1 j2 j3 => 1000000000000 * (dl x i0 i1 i2 + dl4 y j0 j1 j2 j3)),
        S4_sub J (fun j0 j1 j2 j3 => _ - _ - _ - _) (fun j0 j1 j2 j3 => bs fun o => T3 x y c o i0 i1 i2 j0 j1 j2 j3), S4_sub J (fun j0 j1 j2 j3 => _ - _ - _) (fun j0 j1 j2 j3 => bs fun o => T2 x y c o i0 i1 i2 j0 j1 j2 j3),
        S4_sub J (fun j0 j1 j2 j3 => _ - _) (fun j0 j1 j2 j3 => bs fun w => bs fun o => T1 x y c w o i0 i1 i2 j0 j1 j2 j3), S4_sub J (fun j0 j1 j2 j3 => _ + _ - _) (fun _ _ _ _ => (cB : Int)),
        S4_sub J (fun j0 j1 _ _ => _ + _) (fun j0 j1 j2 j3 => (cQ : Int) * Pp c i0 i1 j0 j1 j2 j3), S4_add J (fun j0 j1 _ _ => (cA : Int) * K x y c i0 i1 j0 j1) (fun j0 j1 _ _ => (cP : Int) * Pa c i0 j0 j1),
        S4_smul J (cA : Int) (fun j0 j1 _ _ => K x y c i0 i1 j0 j1), S4_smul J (cP : Int) (fun j0 j1 _ _ => Pa c i0 j0 j1), S4_smul J (cQ : Int) (Pp c i0 i1), S4_const, S4_smul J 1000000000000 (fun j0 j1 j2 j3 => dl x i0 i1 i2 + dl4 y j0 j1 j2 j3),
        S4_add J (fun _ _ _ _ => dl x i0 i1 i2) (fun j0 j1 j2 j3 => dl4 y j0 j1 j2 j3), S4_const, dl4_sum y J, q1, S4_bs J fun o => T2 x y c o i0 i1 i2, S4_bs J fun o => T3 x y c o i0 i1 i2]
    have r1 : S3 I (fun i0 i1 i2 => bs fun w => bs fun o => S4 J (T1 x y c w o i0 i1 i2)) = bs fun w => bs fun o => S3 I fun i0 i1 i2 => S4 J (T1 x y c w o i0 i1 i2) := by
      rw [S3_bs I fun w i0 i1 i2 => bs fun o => S4 J (T1 x y c w o i0 i1 i2)]
      exact bs_ext fun w => S3_bs I fun o i0 i1 i2 => S4 J (T1 x y c w o i0 i1 i2)
    rw [S3_ext I e, S3_add I (fun i0 i1 i2 => _ + _ - _ - _ - _ - _ - _) (fun i0 i1 i2 => 1000000000000 * _), S3_sub I (fun i0 i1 i2 => _ - _ - _ - _ - _), S3_sub I (fun i0 i1 i2 => _ - _ - _ - _), S3_sub I (fun i0 i1 i2 => _ - _ - _),
      S3_sub I (fun i0 i1 i2 => _ - _), S3_sub I (fun i0 i1 i2 => _ + _), S3_add I (fun i0 i1 i2 => (cA : Int) * _), S3_smul I (cA : Int), S3_smul I (cP : Int), S3_smul I (cQ : Int), K_sum, Pa_sum, Pp_sum, S3_const, S3_smul I 1000000000000, S3_add I (fun i0 i1 i2 => dl x i0 i1 i2 * _), S3_const, r1,
      S3_bs I fun o i0 i1 i2 => S4 J (T2 x y c o i0 i1 i2), S3_bs I fun o i0 i1 i2 => S4 J (T3 x y c o i0 i1 i2)]
    have h3 : S3 I (fun i0 i1 i2 => dl x i0 i1 i2 * ((J.length : Int) * J.length * J.length * J.length)) = 3 * (I.length * ties x I) * (J.length * J.length * J.length * J.length) := by
      have := S3_smul I ((J.length : Int) * J.length * J.length * J.length) (dl x)
      rw [dl_sum] at this
      rw [Int.mul_comm (3 * _), ← this]
      exact S3_ext I fun a b d => Int.mul_comm _ _
    rw [h3]
    have h4 : (cB : Int) * (J.length * J.length * J.length * J.length) * (I.length * I.length * I.length) = cB * ((I.length * I.length * I.length) * (J.length * J.length * J.length * J.length)) := by
      rw [Int.mul_assoc, Int.mul_comm ((J.length : Int) * J.length * J.length * J.length)]
    rw [h4]
  have t1 := bs_nonneg fun w => bs_nonneg fun o => T1_nonneg x y c I J w o
  have t2 := bs_nonneg fun o => T2_nonneg x y c I J o
  have t3 := bs_nonneg fun o => T3_nonneg x y c I J o
  omega
end
end BookCrossing.Flag
