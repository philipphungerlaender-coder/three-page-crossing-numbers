import BookCrossing.OnePage.Reduce
import BookCrossing.OnePage.Squares
import BookCrossing.Defs
/-! The lower bound with a large error term for vertices with equal positions. -/
namespace BookCrossing.OnePage
open BookCrossing

def tie (u v : Nat) : Int := if u = v then 1 else 0
theorem tie_bound (u v : Nat) : 0 ≤ tie u v ∧ tie u v ≤ 1 := by unfold tie; split <;> omega
theorem tie_ne {u v : Nat} (h : u ≠ v) : tie u v = 0 := by simp [tie, h]
theorem tie_eq {u v : Nat} (h : u = v) : tie u v = 1 := by simp [tie, h]

theorem cyc_iff (x y z : Nat) : cyc x y z = true ↔ (x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y) := by
  unfold cyc
  simp only [Bool.or_eq_true, Bool.and_eq_true, blt_eq, decide_eq_true_eq]
  omega
theorem crs_alt {x y u v : Nat} (h1 : x ≠ u) (h2 : y ≠ v) (h3 : x ≠ y) (h4 : x ≠ v) (h5 : u ≠ y) (h6 : u ≠ v) (h : crs x y u v = true) : Alternate x y u v := by
  apply Decidable.byContradiction
  intro ha
  have : cyc x u y = cyc x v y := by
    rw [Bool.eq_iff_iff, cyc_iff, cyc_iff]
    unfold Alternate at ha
    omega
  unfold crs at h
  rw [this] at h; simp at h

section
variable {ι κ : Type} (C : Cert) (k : Nat) (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat)
/-- the edges `i0 j0` and `i1 j1` are on the same page and cross -/
def K (i0 i1 : ι) (j0 j1 : κ) : Int := if c i0 j0 = c i1 j1 ∧ Alternate (x i0) (y j0) (x i1) (y j1) then 1 else 0
theorem K_bound (i0 i1 : ι) (j0 j1 : κ) : 0 ≤ K x y c i0 i1 j0 j1 ∧ K x y c i0 i1 j0 j1 ≤ 1 := by unfold K; split <;> omega
/-- the edges `i0 j0` and `i0 j1` are on the same page, or `i0 j0` and `i1 j0` -/
def H (i0 i1 : ι) (j0 j1 : κ) : Int := (if c i0 j0 = c i0 j1 then 1 else 0) + (if c i0 j0 = c i1 j0 then 1 else 0)
theorem H_bound (i0 i1 : ι) (j0 j1 : κ) : 0 ≤ H c i0 i1 j0 j1 ∧ H c i0 i1 j0 j1 ≤ 2 := by unfold H; split <;> split <;> omega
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
/-- a large number -/
def MM : Nat := C.A + C.B + 2 * C.E + k * (2 * CC)
/-- the squares for all pages -/
def SP (i0 i1 i2 i3 : ι) (j0 j1 j2 j3 : κ) : Int := lsum (fun q => SQ C x y (pg c q) i0 i1 i2 i3 j0 j1 j2 j3) (List.range k)
/-- `G - B` with the crossings instead of `T0` and with an error term -/
def G' (i0 i1 i2 i3 : ι) (j0 j1 j2 j3 : κ) : Int :=
  (C.A : Int) * K x y c i0 i1 j0 j1 - C.E * H c i0 i1 j0 j1 - SP C k x y c i0 i1 i2 i3 j0 j1 j2 j3 - C.B + MM C k * (dl4 x i0 i1 i2 i3 + dl4 y j0 j1 j2 j3)
theorem T0_pages (hc : ∀ i j, c i j < k) (i0 i1 : ι) (j0 j1 : κ) (h : crs (x i0) (y j0) (x i1) (y j1) = true → Alternate (x i0) (y j0) (x i1) (y j1)) :
    lsum (fun q => T0 x y (pg c q) i0 i1 j0 j1) (List.range k) ≤ K x y c i0 i1 j0 j1 := by
  unfold T0 pg
  cases hx : crs (x i0) (y j0) (x i1) (y j1)
  · simp only [Bool.false_and, Bool.cond_false, lsum_const]
    have := (K_bound x y c i0 i1 j0 j1).1; omega
  · simp only [Bool.true_and]
    by_cases e : c i0 j0 = c i1 j1
    · have e1 : ∀ q, (bif Nat.beq (c i0 j0) q && Nat.beq (c i1 j1) q then (1 : Int) else 0) = bif Nat.beq (c i0 j0) q then 1 else 0 := by
        intro q; rw [← e, Bool.and_self]
      rw [lsum_ext e1, lsum_page k _ (hc _ _)]
      unfold K
      rw [ite_eq_left ⟨e, h hx⟩]; exact Int.le_refl _
    · have e1 : ∀ q, (bif Nat.beq (c i0 j0) q && Nat.beq (c i1 j1) q then (1 : Int) else 0) = 0 := by
        intro q
        by_cases f : c i0 j0 = q
        · rw [beq_ne (show c i1 j1 ≠ q from fun g => e (f.trans g.symm)), Bool.and_false]; rfl
        · rw [beq_ne f, Bool.false_and]; rfl
      rw [lsum_ext e1, lsum_const]
      have := (K_bound x y c i0 i1 j0 j1).1; omega
theorem same_page (a b : Nat) (ha : a < k) : lsum (fun q => bif Nat.beq a q && Nat.beq b q then (1 : Int) else 0) (List.range k) = if a = b then 1 else 0 := by
  by_cases e : a = b
  · subst e
    rw [ite_eq_left rfl, lsum_ext fun q => show (bif Nat.beq a q && Nat.beq a q then (1 : Int) else 0) = bif Nat.beq a q then 1 else 0 by rw [Bool.and_self], lsum_page k _ ha]
  · rw [ite_eq_right e]
    have e1 : ∀ q, (bif Nat.beq a q && Nat.beq b q then (1 : Int) else 0) = 0 := by
      intro q
      by_cases f : a = q
      · rw [beq_ne (show b ≠ q from fun g => e (f.trans g.symm)), Bool.and_false]; rfl
      · rw [beq_ne f, Bool.false_and]; rfl
    rw [lsum_ext e1, lsum_const]; simp
theorem U0_pages (hc : ∀ i j, c i j < k) (i0 i1 : ι) (j0 j1 : κ) : lsum (fun q => U0 (pg c q) i0 i1 j0 j1) (List.range k) = H c i0 i1 j0 j1 := by
  unfold U0 pg H
  rw [lsum_add, same_page k _ _ (hc _ _), same_page k _ _ (hc _ _)]
theorem SQ_bound (hC : shortC C = true) (g : ι → κ → Bool) (i0 i1 i2 i3 : ι) (j0 j1 j2 j3 : κ) : SQ C x y g i0 i1 i2 i3 j0 j1 j2 j3 ≤ 2 * CC := by
  unfold shortC at hC
  rw [Bool.and_eq_true] at hC
  obtain ⟨h1, h2⟩ := hC
  have key : ∀ (m q d : Nat) (t : T (List Nat) d), short d t = true → ∀ (g h : Nat) (s f f' : Nat → Bool), gram m q (look d t s) g h f f' ≤ CC := by
    intro m q d t ht g h s f f'
    have p1 := (gram_short m q _ (short_look d t s ht) g h f f').2
    have e : (CC : Int) = 274877906944 := rfl
    omega
  have hz : (0 : Int) ≤ CC := Int.natCast_nonneg _
  have b1 : ∀ w, T1 C x y g w i0 i1 i2 i3 j0 j1 j2 j3 ≤ CC := by
    intro w
    have hw : short 4 (C.t w) = true := by cases w <;> assumption
    unfold T1
    cases srt (x i0) (bif w then y j0 else x i1) (bif w then x i1 else y j0) (y j1)
    · exact hz
    · exact key _ _ _ _ hw _ _ _ _ _
  have := b1 false
  have := b1 true
  unfold SQ; omega
theorem SP_bound (hC : shortC C = true) (i0 i1 i2 i3 : ι) (j0 j1 j2 j3 : κ) : SP C k x y c i0 i1 i2 i3 j0 j1 j2 j3 ≤ k * (2 * CC) := by
  have h := lsum_mono (L := List.range k) fun q _ => SQ_bound C x y hC (pg c q) i0 i1 i2 i3 j0 j1 j2 j3
  rw [lsum_const, List.length_range, Int.mul_comm] at h
  exact h
theorem G_split (i0 i1 i2 i3 : ι) (j0 j1 j2 j3 : κ) : G C x y c k i0 i1 i2 i3 j0 j1 j2 j3 = C.A * lsum (fun q => T0 x y (pg c q) i0 i1 j0 j1) (List.range k) - C.E * lsum (fun q => U0 (pg c q) i0 i1 j0 j1) (List.range k) - SP C k x y c i0 i1 i2 i3 j0 j1 j2 j3 := by
  unfold G SP
  rw [← lsum_smul, ← lsum_smul]
  have h := lsum_add (fun q => F C x y (pg c q) i0 i1 i2 i3 j0 j1 j2 j3) (fun q => SQ C x y (pg c q) i0 i1 i2 i3 j0 j1 j2 j3) (List.range k)
  have h2 := lsum_add (fun q => F C x y (pg c q) i0 i1 i2 i3 j0 j1 j2 j3 + SQ C x y (pg c q) i0 i1 i2 i3 j0 j1 j2 j3) (fun q => (C.E : Int) * U0 (pg c q) i0 i1 j0 j1) (List.range k)
  rw [lsum_ext (fun q => show F C x y (pg c q) i0 i1 i2 i3 j0 j1 j2 j3 + SQ C x y (pg c q) i0 i1 i2 i3 j0 j1 j2 j3 + (C.E : Int) * U0 (pg c q) i0 i1 j0 j1 = (C.A : Int) * T0 x y (pg c q) i0 i1 j0 j1 by unfold F; omega)] at h2
  omega
theorem G_le (hxy : ∀ i j, x i ≠ y j) (hc : ∀ i j, c i j < k) (i0 i1 i2 i3 : ι) (j0 j1 j2 j3 : κ) (hi : Dst4 x i0 i1 i2 i3) (hj : Dst4 y j0 j1 j2 j3) :
    G C x y c k i0 i1 i2 i3 j0 j1 j2 j3 + -(C.B : Int) ≤ G' C k x y c i0 i1 i2 i3 j0 j1 j2 j3 := by
  have h := T0_pages k x y c hc i0 i1 j0 j1 (crs_alt hi.1.1 hj.1.1 (hxy _ _) (hxy _ _) (hxy _ _) (hxy _ _))
  have h1 := dl4_nonneg x i0 i1 i2 i3
  have h2 := dl4_nonneg y j0 j1 j2 j3
  have h3 := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg C.A)
  have h4 : (0 : Int) ≤ MM C k * (dl4 x i0 i1 i2 i3 + dl4 y j0 j1 j2 j3) := Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
  rw [G_split, U0_pages k c hc]
  unfold G'
  omega
theorem G'_tie (hC : shortC C = true) (i0 i1 i2 i3 : ι) (j0 j1 j2 j3 : κ) (h : ¬ Dst4 x i0 i1 i2 i3 ∨ ¬ Dst4 y j0 j1 j2 j3) : 0 ≤ G' C k x y c i0 i1 i2 i3 j0 j1 j2 j3 := by
  have h1 := dl4_nonneg x i0 i1 i2 i3
  have h2 := dl4_nonneg y j0 j1 j2 j3
  have h3 : 1 ≤ dl4 x i0 i1 i2 i3 + dl4 y j0 j1 j2 j3 := by
    rcases h with h | h
    · have := dl4_pos x i0 i1 i2 i3 h; omega
    · have := dl4_pos y j0 j1 j2 j3 h; omega
  have hK := K_bound x y c i0 i1 j0 j1
  have hH := H_bound c i0 i1 j0 j1
  have k2 : 0 ≤ (C.A : Int) * K x y c i0 i1 j0 j1 := Int.mul_nonneg (Int.natCast_nonneg _) hK.1
  have k7 : (C.E : Int) * H c i0 i1 j0 j1 ≤ C.E * 2 := Int.mul_le_mul_of_nonneg_left hH.2 (Int.natCast_nonneg _)
  have k3 : (MM C k : Int) * 1 ≤ MM C k * (dl4 x i0 i1 i2 i3 + dl4 y j0 j1 j2 j3) := Int.mul_le_mul_of_nonneg_left h3 (Int.natCast_nonneg _)
  have k4 := SP_bound C k x y c hC i0 i1 i2 i3 j0 j1 j2 j3
  have k5 : (MM C k : Int) = C.A + C.B + 2 * C.E + k * (2 * CC) := by unfold MM; simp only [Int.natCast_add, Int.natCast_mul]; rfl
  have k6 : (0 : Int) ≤ C.A := Int.natCast_nonneg _
  unfold G'
  omega
end
theorem sym3_nonneg {α : Type} (f : α → α → α → Int) (P : α → α → α → Prop) (a b d : α) (hP : P a b d ∧ P a d b ∧ P b a d ∧ P b d a ∧ P d a b ∧ P d b a) (h : ∀ u v w, P u v w → 0 ≤ f u v w) :
    0 ≤ sym3 f a b d := by
  have h1 := h _ _ _ hP.1
  have h2 := h _ _ _ hP.2.1
  have h3 := h _ _ _ hP.2.2.1
  have h4 := h _ _ _ hP.2.2.2.1
  have h5 := h _ _ _ hP.2.2.2.2.1
  have h6 := h _ _ _ hP.2.2.2.2.2
  simp only [sym3]; omega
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
theorem sym4_nonneg' {α : Type} (f : α → α → α → α → Int) (a b d e : α) (h : ∀ u v w z, 0 ≤ f u v w z) : 0 ≤ sym4 f a b d e := by
  have key : ∀ u v w z, 0 ≤ sym3 (f u) v w z := fun u v w z => sym3_nonneg (f u) (fun _ _ _ => True) v w z (by simp) fun v' w' z' _ => h u v' w' z'
  have k1 := key a b d e
  have k2 := key b a d e
  have k3 := key d a b e
  have k4 := key e a b d
  simp only [sym4]; omega
/-- comparison of two sums over all orders if all orders have the property `P` -/
theorem sym3_mono' {α : Type} (P : α → α → α → Prop) (f g : α → α → α → Int) (a b d : α) (hP : P a b d ∧ P a d b ∧ P b a d ∧ P b d a ∧ P d a b ∧ P d b a) (h : ∀ u v w, P u v w → f u v w ≤ g u v w) :
    sym3 f a b d ≤ sym3 g a b d := by
  have h1 := h _ _ _ hP.1
  have h2 := h _ _ _ hP.2.1
  have h3 := h _ _ _ hP.2.2.1
  have h4 := h _ _ _ hP.2.2.2.1
  have h5 := h _ _ _ hP.2.2.2.2.1
  have h6 := h _ _ _ hP.2.2.2.2.2
  simp only [sym3]; omega
theorem sym4_mono' {α : Type} (P : α → α → α → α → Prop) (f g : α → α → α → α → Int) (a b d e : α)
    (hP : ∀ u v w z, P u v w z → P v u w z ∧ P u w v z ∧ P u v z w) (h0 : P a b d e) (h : ∀ u v w z, P u v w z → f u v w z ≤ g u v w z) :
    sym4 f a b d e ≤ sym4 g a b d e := by
  have s12 := fun u v w z k => (hP u v w z k).1
  have s23 := fun u v w z k => (hP u v w z k).2.1
  have s34 := fun u v w z k => (hP u v w z k).2.2
  have key : ∀ u v w z, P u v w z → sym3 (f u) v w z ≤ sym3 (g u) v w z := by
    intro u v w z k
    have k1 := s34 _ _ _ _ k
    have k2 := s23 _ _ _ _ k
    have k3 := s34 _ _ _ _ k2
    have k4 := s23 _ _ _ _ k1
    have k5 := s34 _ _ _ _ k4
    exact sym3_mono' (P u) (f u) (g u) v w z ⟨k, k1, k2, k3, k4, k5⟩ fun v' w' z' h' => h u v' w' z' h'
  have a1 := key a b d e h0
  have a2 := key b a d e (s12 _ _ _ _ h0)
  have a3 := key d a b e (s12 _ _ _ _ (s23 _ _ _ _ h0))
  have a4 := key e a b d (s12 _ _ _ _ (s23 _ _ _ _ (s34 _ _ _ _ h0)))
  simp only [sym4]; omega
section
variable {ι κ : Type} (C : Cert) (k : Nat) (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat)
/-- the pointwise inequality for all vertices -/
theorem sym_nonneg (hC : certOK C k) (hxy : ∀ i j, x i ≠ y j) (hc : ∀ i j, c i j < k) (i0 i1 i2 i3 : ι) (j0 j1 j2 j3 : κ) : 0 ≤ sym (G' C k x y c) i0 i1 i2 i3 j0 j1 j2 j3 := by
  unfold sym
  by_cases hi : Dst4 x i0 i1 i2 i3
  · by_cases hj : Dst4 y j0 j1 j2 j3
    · have h := distinct C k hC x y c hc hxy i0 i1 i2 i3 j0 j1 j2 j3 hi.1.1.symm ⟨hi.1.2.1.symm, hi.1.2.2.symm⟩ ⟨hi.2.1.symm, hi.2.2.1.symm, hi.2.2.2.symm⟩
        hj.1.1.symm ⟨hj.1.2.1.symm, hj.1.2.2.symm⟩ ⟨hj.2.1.symm, hj.2.2.1.symm, hj.2.2.2.symm⟩
      have e := sym_add (G C x y c k) (fun _ _ _ _ _ _ _ _ => -(C.B : Int)) i0 i1 i2 i3 j0 j1 j2 j3
      rw [sym_const] at e
      have h' : sym (fun a b d e p q r s => G C x y c k a b d e p q r s + -(C.B : Int)) i0 i1 i2 i3 j0 j1 j2 j3 ≤ sym (G' C k x y c) i0 i1 i2 i3 j0 j1 j2 j3 := by
        unfold sym
        apply sym4_mono' (fun a b d e => Dst4 x a b d e) _ _ i0 i1 i2 i3 (fun u v w z hu => by unfold Dst4 Dst at *; omega) hi
        intro a b d e hd
        apply sym4_mono' (fun p q r s => Dst4 y p q r s) _ _ j0 j1 j2 j3 (fun u v w z hu => by unfold Dst4 Dst at *; omega) hj
        intro p q r s hp
        exact G_le C k x y c hxy hc a b d e p q r s hd hp
      unfold sym at h h' e; omega
    · apply sym4_nonneg' _ i0 i1 i2 i3
      intro k0 k1 k2 k3
      exact sym4_nonneg y _ j0 j1 j2 j3 hj fun l0 l1 l2 l3 h => G'_tie C k x y c hC.1 _ _ _ _ _ _ _ _ (Or.inr h)
  · apply sym4_nonneg x _ i0 i1 i2 i3 hi
    intro k0 k1 k2 k3 hk
    exact sym4_nonneg' _ j0 j1 j2 j3 fun l0 l1 l2 l3 => G'_tie C k x y c hC.1 _ _ _ _ _ _ _ _ (Or.inl hk)
end

/-! ## Summation -/
section
variable {ι κ : Type} (C : Cert) (k : Nat) (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (I : List ι) (J : List κ)
/-- twice the number of crossings, also between edges with a common vertex -/
def KS : Int := lsum (fun i0 => lsum (fun i1 => lsum (fun j0 => lsum (fun j1 => K x y c i0 i1 j0 j1) J) J) I) I
/-- number of pairs of edges with a common vertex on the same page, weighted -/
def HS : Int := lsum (fun i0 => lsum (fun i1 => lsum (fun j0 => lsum (fun j1 => H c i0 i1 j0 j1) J) J) I) I
/-- number of pairs with the same position -/
def ties {α : Type} (p : α → Nat) (L : List α) : Int := lsum (fun a => lsum (fun b => tie (p a) (p b)) L) L

theorem S4_two {α : Type} (L : List α) (F : α → α → Int) : S4 L (fun a b _ _ => F a b) = L.length * L.length * lsum (fun a => lsum (F a) L) L := by
  simp only [S4, S3, lsum_const]
  rw [lsum_ext (fun a => lsum_ext (fun b => Int.mul_assoc _ _ _) L), lsum_ext (fun a => lsum_smul_right ((L.length : Int) * L.length) (F a) L), lsum_smul_right, Int.mul_comm]
theorem two_sum (W : ι → ι → κ → κ → Int) : S4 I (fun i0 i1 _ _ => S4 J fun j0 j1 _ _ => W i0 i1 j0 j1) =
    I.length * I.length * (J.length * J.length) * lsum (fun i0 => lsum (fun i1 => lsum (fun j0 => lsum (fun j1 => W i0 i1 j0 j1) J) J) I) I := by
  rw [S4_ext I fun i0 i1 _ _ => S4_two J fun j0 j1 => W i0 i1 j0 j1, S4_two I fun i0 i1 => (J.length : Int) * J.length * lsum (fun j0 => lsum (fun j1 => W i0 i1 j0 j1) J) J]
  rw [lsum_ext (fun i0 => lsum_smul ((J.length : Int) * J.length) (fun i1 => lsum (fun j0 => lsum (fun j1 => W i0 i1 j0 j1) J) J) I), lsum_smul]
  exact (Int.mul_assoc _ _ _).symm
theorem K_sum : S4 I (fun i0 i1 _ _ => S4 J fun j0 j1 _ _ => K x y c i0 i1 j0 j1) = I.length * I.length * (J.length * J.length) * KS x y c I J := two_sum I J (K x y c)
theorem H_sum : S4 I (fun i0 i1 _ _ => S4 J fun j0 j1 _ _ => H c i0 i1 j0 j1) = I.length * I.length * (J.length * J.length) * HS c I J := two_sum I J (H c)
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
theorem S4_lsum {α β : Type} (L : List α) (L' : List β) (F : α → α → α → α → β → Int) : S4 L (fun a b c d => lsum (F a b c d) L') = lsum (fun q => S4 L fun a b c d => F a b c d q) L' := by
  show lsum (fun a => S3 L fun b c d => lsum (F a b c d) L') L = _
  rw [lsum_ext fun a => S3_lsum L L' (F a), lsum_comm]
  rfl
theorem SP_nonneg : 0 ≤ S4 I fun i0 i1 i2 i3 => S4 J (SP C k x y c i0 i1 i2 i3) := by
  have e : ∀ i0 i1 i2 i3, S4 J (SP C k x y c i0 i1 i2 i3) = lsum (fun q => S4 J (SQ C x y (pg c q) i0 i1 i2 i3)) (List.range k) := fun i0 i1 i2 i3 => S4_lsum J (List.range k) fun j0 j1 j2 j3 q => SQ C x y (pg c q) i0 i1 i2 i3 j0 j1 j2 j3
  rw [S4_ext I e, S4_lsum I (List.range k) fun i0 i1 i2 i3 q => S4 J (SQ C x y (pg c q) i0 i1 i2 i3)]
  exact lsum_nonneg (fun q => SQ_nonneg C x y (pg c q) I J) _
theorem S4_sym4_out {α β : Type} (J : List β) (F : α → α → α → α → β → β → β → β → Int) (a b c d : α) :
    S4 J (fun u v w z => sym4 (fun i0 i1 i2 i3 => F i0 i1 i2 i3 u v w z) a b c d) = sym4 (fun i0 i1 i2 i3 => S4 J (F i0 i1 i2 i3)) a b c d := by
  simp only [sym4, sym3, S4_add]
/-- The lower bound for the vertices in the lists `I` and `J`, with an error term for equal positions. -/
theorem crude (hC : certOK C k) (hxy : ∀ i j, x i ≠ y j) (hc : ∀ i j, c i j < k) :
    (C.B : Int) * ((I.length * I.length * I.length * I.length) * (J.length * J.length * J.length * J.length)) + C.E * (I.length * I.length * (J.length * J.length) * HS c I J) ≤ C.A * (I.length * I.length * (J.length * J.length) * KS x y c I J)
      + MM C k * (6 * (I.length * I.length * ties x I) * (J.length * J.length * J.length * J.length) + 6 * (J.length * J.length * ties y J) * (I.length * I.length * I.length * I.length)) := by
  have h0 : 0 ≤ S4 I fun i0 i1 i2 i3 => S4 J fun j0 j1 j2 j3 => sym4 (fun i0 i1 i2 i3 => sym4 (G' C k x y c i0 i1 i2 i3) j0 j1 j2 j3) i0 i1 i2 i3 :=
    S4_nonneg I fun i0 i1 i2 i3 => S4_nonneg J fun j0 j1 j2 j3 => sym_nonneg C k x y c hC hxy hc i0 i1 i2 i3 j0 j1 j2 j3
  have h1 : (S4 I fun i0 i1 i2 i3 => S4 J fun j0 j1 j2 j3 => sym4 (fun i0 i1 i2 i3 => sym4 (G' C k x y c i0 i1 i2 i3) j0 j1 j2 j3) i0 i1 i2 i3) = 576 * S4 I fun i0 i1 i2 i3 => S4 J (G' C k x y c i0 i1 i2 i3) := by
    have e : ∀ i0 i1 i2 i3, S4 J (fun j0 j1 j2 j3 => sym4 (fun i0 i1 i2 i3 => sym4 (G' C k x y c i0 i1 i2 i3) j0 j1 j2 j3) i0 i1 i2 i3) = sym4 (fun i0 i1 i2 i3 => 24 * S4 J (G' C k x y c i0 i1 i2 i3)) i0 i1 i2 i3 := by
      intro i0 i1 i2 i3
      rw [S4_sym4_out J (fun i0 i1 i2 i3 => sym4 (G' C k x y c i0 i1 i2 i3))]
      exact sym4_ext (fun k0 k1 k2 k3 => S4_sym4 J (G' C k x y c k0 k1 k2 k3)) _ _ _ _
    rw [S4_ext I e]
    have := S4_sym4 I fun i0 i1 i2 i3 => 24 * S4 J (G' C k x y c i0 i1 i2 i3)
    rw [S4_smul] at this
    refine this.trans ?_
    omega
  have h2 : S4 I (fun i0 i1 i2 i3 => S4 J (G' C k x y c i0 i1 i2 i3)) = C.A * (I.length * I.length * (J.length * J.length) * KS x y c I J) - C.E * (I.length * I.length * (J.length * J.length) * HS c I J) - S4 I (fun i0 i1 i2 i3 => S4 J (SP C k x y c i0 i1 i2 i3))
      - C.B * ((I.length * I.length * I.length * I.length) * (J.length * J.length * J.length * J.length))
      + MM C k * (6 * (I.length * I.length * ties x I) * (J.length * J.length * J.length * J.length) + 6 * (J.length * J.length * ties y J) * (I.length * I.length * I.length * I.length)) := by
    have e : ∀ i0 i1 i2 i3, S4 J (G' C k x y c i0 i1 i2 i3) = C.A * S4 J (fun j0 j1 _ _ => K x y c i0 i1 j0 j1) - C.E * S4 J (fun j0 j1 _ _ => H c i0 i1 j0 j1) - S4 J (SP C k x y c i0 i1 i2 i3) - C.B * (J.length * J.length * J.length * J.length)
        + MM C k * (dl4 x i0 i1 i2 i3 * (J.length * J.length * J.length * J.length) + 6 * (J.length * J.length * ties y J)) := by
      intro i0 i1 i2 i3
      show S4 J (fun j0 j1 j2 j3 => (C.A : Int) * K x y c i0 i1 j0 j1 - C.E * H c i0 i1 j0 j1 - SP C k x y c i0 i1 i2 i3 j0 j1 j2 j3 - C.B + MM C k * (dl4 x i0 i1 i2 i3 + dl4 y j0 j1 j2 j3)) = _
      rw [S4_add J (fun j0 j1 j2 j3 => _ - _ - _ - _) (fun j0 j1 j2 j3 => (MM C k : Int) * (dl4 x i0 i1 i2 i3 + dl4 y j0 j1 j2 j3)),
        S4_sub J (fun j0 j1 j2 j3 => _ - _ - _) (fun _ _ _ _ => (C.B : Int)), S4_sub J (fun j0 j1 _ _ => (C.A : Int) * K x y c i0 i1 j0 j1 - C.E * H c i0 i1 j0 j1) (fun j0 j1 j2 j3 => SP C k x y c i0 i1 i2 i3 j0 j1 j2 j3),
        S4_sub J (fun j0 j1 _ _ => (C.A : Int) * K x y c i0 i1 j0 j1) (fun j0 j1 _ _ => (C.E : Int) * H c i0 i1 j0 j1), S4_smul J (C.E : Int) (fun j0 j1 _ _ => H c i0 i1 j0 j1),
        S4_smul J (C.A : Int) (fun j0 j1 _ _ => K x y c i0 i1 j0 j1), S4_const, S4_smul J (MM C k : Int) (fun j0 j1 j2 j3 => dl4 x i0 i1 i2 i3 + dl4 y j0 j1 j2 j3),
        S4_add J (fun _ _ _ _ => dl4 x i0 i1 i2 i3) (fun j0 j1 j2 j3 => dl4 y j0 j1 j2 j3), S4_const, dl4_sum y J]
    rw [S4_ext I e, S4_add I (fun i0 i1 i2 i3 => _ - _ - _ - _) (fun i0 i1 i2 i3 => (MM C k : Int) * _), S4_sub I (fun i0 i1 i2 i3 => _ - _ - _), S4_sub I (fun i0 i1 i2 i3 => _ - _),
      S4_sub I (fun i0 i1 i2 i3 => (C.A : Int) * _) (fun i0 i1 i2 i3 => (C.E : Int) * _), S4_smul I (C.A : Int), S4_smul I (C.E : Int), K_sum, H_sum, S4_const,
      S4_smul I (MM C k : Int), S4_add I (fun i0 i1 i2 i3 => dl4 x i0 i1 i2 i3 * _), S4_const]
    have h3 : S4 I (fun i0 i1 i2 i3 => dl4 x i0 i1 i2 i3 * ((J.length : Int) * J.length * J.length * J.length)) = 6 * (I.length * I.length * ties x I) * (J.length * J.length * J.length * J.length) := by
      have := S4_smul I ((J.length : Int) * J.length * J.length * J.length) (dl4 x)
      rw [dl4_sum] at this
      rw [Int.mul_comm (6 * _), ← this]
      exact S4_ext I fun a b d e => Int.mul_comm _ _
    rw [h3]
    have h4 : (C.B : Int) * (J.length * J.length * J.length * J.length) * (I.length * I.length * I.length * I.length) = C.B * ((I.length * I.length * I.length * I.length) * (J.length * J.length * J.length * J.length)) := by
      rw [Int.mul_assoc, Int.mul_comm ((J.length : Int) * J.length * J.length * J.length)]
    rw [h4]
  have t1 := SP_nonneg C k x y c I J
  omega
end
end BookCrossing.OnePage
