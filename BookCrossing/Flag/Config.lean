import BookCrossing.Flag.Terms
/-! The terms for three vertices `i0, i1, i2` of the first part and three vertices `j0, j1, j2` of the second part, and their sum over all orders. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

section
variable {ι κ : Type}
def T0 (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (i0 i1 : ι) (j0 j1 : κ) : Int := t0 (x i0) (y j0) (x i1) (y j1) (c i0 j0) (c i1 j1)
def T1 (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (i0 i1 i2 : ι) (j0 j1 j2 : κ) : Int :=
  t1 (x i0) (x i1) (x i2) (y j0) (c i0 j0) (c i1 j0) (c i2 j0) (y j1) (c i0 j1) (c i1 j1) (c i2 j1) (y j2) (c i0 j2) (c i1 j2) (c i2 j2)
def T3 (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (i0 i1 i2 : ι) (j0 j1 j2 : κ) : Int :=
  t3 (x i0) (y j0) (c i0 j0) (x i1) (y j1) (c i1 j0) (c i0 j1) (c i1 j1) (x i2) (y j2) (c i2 j0) (c i0 j2) (c i2 j2)
def T2 (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (i0 i1 i2 : ι) (j0 j1 j2 : κ) : Int := T1 y x (fun j i => c i j) j0 j1 j2 i0 i1 i2
def G (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (i0 i1 i2 : ι) (j0 j1 j2 : κ) : Int :=
  (cA : Int) * T0 x y c i0 i1 j0 j1 - cB - T1 x y c i0 i1 i2 j0 j1 j2 - T2 x y c i0 i1 i2 j0 j1 j2 - T3 x y c i0 i1 i2 j0 j1 j2
end

/-- sum over the six orders of `a, b, c` -/
def sym3 {α : Type} (f : α → α → α → Int) (a b c : α) : Int := f a b c + f a c b + (f b a c + f b c a) + (f c a b + f c b a)
def half3 {α : Type} (f : α → α → α → Int) (a b c : α) : Int := f a b c + f b a c + f c a b
/-- sum over all orders of the three vertices in both parts -/
def H {ι κ : Type} (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (i0 i1 i2 : ι) (j0 j1 j2 : κ) : Int :=
  sym3 (fun i0 i1 i2 => sym3 (G x y c i0 i1 i2) j0 j1 j2) i0 i1 i2

theorem sym3_congr {α : Type} {P : α → Prop} {f g : α → α → α → Int} (h : ∀ u v w, P u → P v → P w → f u v w = g u v w) {a b c : α} (ha : P a) (hb : P b) (hc : P c) :
    sym3 f a b c = sym3 g a b c := by
  simp only [sym3]
  rw [h a b c ha hb hc, h a c b ha hc hb, h b a c hb ha hc, h b c a hb hc ha, h c a b hc ha hb, h c b a hc hb ha]
theorem sym3_add {α : Type} (f g : α → α → α → Int) (a b c : α) : sym3 (fun u v w => f u v w + g u v w) a b c = sym3 f a b c + sym3 g a b c := by simp only [sym3]; omega
theorem sym3_sub {α : Type} (f g : α → α → α → Int) (a b c : α) : sym3 (fun u v w => f u v w - g u v w) a b c = sym3 f a b c - sym3 g a b c := by simp only [sym3]; omega
theorem sym3_smul {α : Type} (r : Int) (f : α → α → α → Int) (a b c : α) : sym3 (fun u v w => r * f u v w) a b c = r * sym3 f a b c := by simp only [sym3, Int.mul_add]
theorem sym3_const {α : Type} (r : Int) (a b c : α) : sym3 (fun _ _ _ => r) a b c = 6 * r := by simp only [sym3]; omega
theorem sym3_ext {α : Type} {f g : α → α → α → Int} (h : ∀ u v w, f u v w = g u v w) (a b c : α) : sym3 f a b c = sym3 g a b c := by simp only [sym3, h]
/-- the sum does not depend on the order of `a, b, c` -/
theorem sym3_perm {α : Type} (f : α → α → α → Int) (a b c : α) :
    sym3 f a c b = sym3 f a b c ∧ sym3 f b a c = sym3 f a b c ∧ sym3 f b c a = sym3 f a b c ∧ sym3 f c a b = sym3 f a b c ∧ sym3 f c b a = sym3 f a b c := by
  simp only [sym3]; omega
theorem sym3_half {α : Type} (f : α → α → α → Int) (h : ∀ u v w, f u v w = f u w v) (a b c : α) : sym3 f a b c = 2 * half3 f a b c := by
  simp only [sym3, half3]
  rw [h a c b, h b c a, h c b a]; omega

theorem t1_comm (x0 x1 x2 y c0 c1 c2 z a b c z' a' b' c' : Nat) : t1 x0 x1 x2 y c0 c1 c2 z a b c z' a' b' c' = t1 x0 x1 x2 y c0 c1 c2 z' a' b' c' z a b c := by
  unfold t1
  rw [lsum_ext fun R => Int.mul_comm _ _]
theorem t3_comm (x y t a b u v w a' b' u' v' w' : Nat) : t3 x y t a b u v w a' b' u' v' w' = t3 x y t a' b' u' v' w' a b u v w := by
  unfold t3
  rw [lsum_ext fun R => Int.mul_comm _ _]

section
variable {ι κ : Type} (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat)
theorem T1_comm (i0 i1 i2 : ι) (j0 j1 j2 : κ) : T1 x y c i0 i1 i2 j0 j1 j2 = T1 x y c i0 i1 i2 j0 j2 j1 := by unfold T1; exact t1_comm ..
theorem T2_comm (i0 i1 i2 : ι) (j0 j1 j2 : κ) : T2 x y c i0 i1 i2 j0 j1 j2 = T2 x y c i0 i2 i1 j0 j1 j2 := by unfold T2 T1; exact t1_comm ..
theorem T3_comm (i0 i1 i2 : ι) (j0 j1 j2 : κ) : T3 x y c i0 i1 i2 j0 j2 j1 = T3 x y c i0 i2 i1 j0 j1 j2 := by unfold T3; exact t3_comm ..
theorem H_half (i0 i1 i2 : ι) (j0 j1 j2 : κ) : H x y c i0 i1 i2 j0 j1 j2 =
    (cA : Int) * sym3 (fun i0 i1 _ => sym3 (fun j0 j1 _ => T0 x y c i0 i1 j0 j1) j0 j1 j2) i0 i1 i2 - 36 * cB
      - 2 * (sym3 (fun i0 i1 i2 => half3 (T1 x y c i0 i1 i2) j0 j1 j2) i0 i1 i2 + sym3 (fun j0 j1 j2 => half3 (fun i0 i1 i2 => T2 x y c i0 i1 i2 j0 j1 j2) i0 i1 i2) j0 j1 j2
        + sym3 (fun i0 i1 i2 => half3 (T3 x y c i0 i1 i2) j0 j1 j2) i0 i1 i2) := by
  have e1 : ∀ i0 i1 i2, sym3 (T1 x y c i0 i1 i2) j0 j1 j2 = 2 * half3 (T1 x y c i0 i1 i2) j0 j1 j2 := fun i0 i1 i2 => sym3_half _ (T1_comm x y c i0 i1 i2) _ _ _
  have e2 : sym3 (fun i0 i1 i2 => sym3 (T2 x y c i0 i1 i2) j0 j1 j2) i0 i1 i2 = 2 * sym3 (fun j0 j1 j2 => half3 (fun i0 i1 i2 => T2 x y c i0 i1 i2 j0 j1 j2) i0 i1 i2) j0 j1 j2 := by
    have : sym3 (fun i0 i1 i2 => sym3 (T2 x y c i0 i1 i2) j0 j1 j2) i0 i1 i2 = sym3 (fun j0 j1 j2 => sym3 (fun i0 i1 i2 => T2 x y c i0 i1 i2 j0 j1 j2) i0 i1 i2) j0 j1 j2 := by
      simp only [sym3]; omega
    rw [this, ← sym3_smul]
    exact sym3_ext (fun j0 j1 j2 => sym3_half _ (fun i0 i1 i2 => T2_comm x y c i0 i1 i2 j0 j1 j2) _ _ _) _ _ _
  have e3 : sym3 (fun i0 i1 i2 => sym3 (T3 x y c i0 i1 i2) j0 j1 j2) i0 i1 i2 = 2 * sym3 (fun i0 i1 i2 => half3 (T3 x y c i0 i1 i2) j0 j1 j2) i0 i1 i2 := by
    have h := T3_comm x y c
    simp only [sym3, half3]
    rw [h i0 i1 i2 j0 j1 j2, h i0 i1 i2 j1 j0 j2, h i0 i1 i2 j2 j0 j1, h i0 i2 i1 j0 j1 j2, h i0 i2 i1 j1 j0 j2, h i0 i2 i1 j2 j0 j1,
      h i1 i0 i2 j0 j1 j2, h i1 i0 i2 j1 j0 j2, h i1 i0 i2 j2 j0 j1, h i1 i2 i0 j0 j1 j2, h i1 i2 i0 j1 j0 j2, h i1 i2 i0 j2 j0 j1,
      h i2 i0 i1 j0 j1 j2, h i2 i0 i1 j1 j0 j2, h i2 i0 i1 j2 j0 j1, h i2 i1 i0 j0 j1 j2, h i2 i1 i0 j1 j0 j2, h i2 i1 i0 j2 j0 j1]
    omega
  have e : ∀ i0 i1 i2, sym3 (G x y c i0 i1 i2) j0 j1 j2 = (cA : Int) * sym3 (fun j0 j1 _ => T0 x y c i0 i1 j0 j1) j0 j1 j2 - 6 * cB - 2 * half3 (T1 x y c i0 i1 i2) j0 j1 j2
      - sym3 (T2 x y c i0 i1 i2) j0 j1 j2 - sym3 (T3 x y c i0 i1 i2) j0 j1 j2 := by
    intro i0 i1 i2
    show sym3 (fun j0 j1 j2 => (cA : Int) * T0 x y c i0 i1 j0 j1 - cB - T1 x y c i0 i1 i2 j0 j1 j2 - T2 x y c i0 i1 i2 j0 j1 j2 - T3 x y c i0 i1 i2 j0 j1 j2) j0 j1 j2 = _
    rw [sym3_sub, sym3_sub, sym3_sub, sym3_sub, sym3_smul (cA : Int) (fun j0 j1 _ => T0 x y c i0 i1 j0 j1), sym3_const, e1]
  unfold H
  rw [sym3_ext e, sym3_sub, sym3_sub, sym3_sub, sym3_sub, sym3_smul, sym3_const, sym3_smul, e2, e3]
  omega
end
end BookCrossing.Flag
