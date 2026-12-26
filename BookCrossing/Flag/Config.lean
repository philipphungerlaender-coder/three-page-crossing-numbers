import BookCrossing.Flag.Terms
/-! The terms for three vertices `i0, i1, i2` of the first part and four vertices `j0, j1, j2, j3` of the second part, and their sum over all orders. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

/-- sum over both truth values -/
def bs {R : Type} [Add R] (f : Bool → R) : R := f false + f true
def tab1 (w : Bool) : List (List (List (List Nat))) := bif w then tab1b else tab1a

section
variable {ι κ : Type}
def T0 (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (i0 i1 : ι) (j0 j1 : κ) : Int := t0 (x i0) (y j0) (x i1) (y j1) (c i0 j0) (c i1 j1)
/-- two edges with a common vertex are on the same page (`t0` with chords that cross) -/
def Pa (c : ι → κ → Nat) (i : ι) (j j' : κ) : Int := t0 0 2 1 3 (c i j) (c i j')
def Pb (c : ι → κ → Nat) (i i' : ι) (j : κ) : Int := t0 0 2 1 3 (c i j) (c i' j)
/-- two edges at `i` are on the same page, and two edges at `i'` as well -/
def Pp (c : ι → κ → Nat) (i i' : ι) (j0 j1 j2 j3 : κ) : Int := Pa c i j0 j1 * Pa c i' j2 j3
/-- the terms without the functions in the tables -/
def E0 (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (i0 i1 : ι) (j0 j1 j2 j3 : κ) : Int := (cA : Int) * T0 x y c i0 i1 j0 j1 + cP * Pa c i0 j0 j1 - cQ * Pp c i0 i1 j0 j1 j2 j3
/-- roots `i0, i1, i2, j0, j1`; `w` tells whether `j0` or `i2` comes third in the cyclic order -/
def T1 (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (w o : Bool) (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) : Int :=
  t1 (tab1 w) o (x i0) (x i1) (bif w then y j0 else x i2) (bif w then x i2 else y j0) (y j1) (c i0 j0) (c i0 j1) (c i1 j0) (c i1 j1) (c i2 j0) (c i2 j1)
    (y j2) (c i0 j2) (c i1 j2) (c i2 j2) (y j3) (c i0 j3) (c i1 j3) (c i2 j3)
/-- roots `i0, j0, j1, j2, j3` -/
def T2 (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (o : Bool) (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) : Int :=
  t2 tab2 o (x i0) (y j0) (y j1) (y j2) (y j3) (c i0 j0) (c i0 j1) (c i0 j2) (c i0 j3) (x i1) (c i1 j0) (c i1 j1) (c i1 j2) (c i1 j3) (x i2) (c i2 j0) (c i2 j1) (c i2 j2) (c i2 j3)
/-- roots `i0, j0, j1` -/
def T3 (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (o : Bool) (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) : Int :=
  t3 tab3 o (x i0) (y j0) (y j1) (c i0 j0) (c i0 j1) (x i1) (y j2) (c i1 j0) (c i1 j1) (c i0 j2) (c i1 j2) (x i2) (y j3) (c i2 j0) (c i2 j1) (c i0 j3) (c i2 j3)
def G (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) : Int :=
  E0 x y c i0 i1 j0 j1 j2 j3 - cB - bs (fun w => bs fun o => T1 x y c w o i0 i1 i2 j0 j1 j2 j3) - bs (fun o => T2 x y c o i0 i1 i2 j0 j1 j2 j3) - bs (fun o => T3 x y c o i0 i1 i2 j0 j1 j2 j3)
end

/-- sum over the six orders of `a, b, c` -/
def sym3 {α : Type} (f : α → α → α → Int) (a b c : α) : Int := f a b c + f a c b + (f b a c + f b c a) + (f c a b + f c b a)
def half3 {α : Type} (f : α → α → α → Int) (a b c : α) : Int := f a b c + f b a c + f c a b
/-- sum over the 24 orders of `a, b, c, d` -/
def sym4 {α : Type} (f : α → α → α → α → Int) (a b c d : α) : Int := sym3 (f a) b c d + sym3 (f b) a c d + (sym3 (f c) a b d + sym3 (f d) a b c)
/-- the first two arguments in all orders, the other two in one order -/
def half4 {α : Type} (f : α → α → α → α → Int) (a b c d : α) : Int := half3 (f a) b c d + half3 (f b) a c d + (half3 (f c) a b d + half3 (f d) a b c)
/-- sum over all orders of the vertices in both parts -/
def H {ι κ : Type} (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) : Int :=
  sym3 (fun i0 i1 i2 => sym4 (G x y c i0 i1 i2) j0 j1 j2 j3) i0 i1 i2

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

theorem sym4_congr {α : Type} {P : α → Prop} {f g : α → α → α → α → Int} (h : ∀ u v w z, P u → P v → P w → P z → f u v w z = g u v w z) {a b c d : α} (ha : P a) (hb : P b) (hc : P c) (hd : P d) :
    sym4 f a b c d = sym4 g a b c d := by
  simp only [sym4]
  rw [sym3_congr (fun u v w => h a u v w ha) hb hc hd, sym3_congr (fun u v w => h b u v w hb) ha hc hd, sym3_congr (fun u v w => h c u v w hc) ha hb hd, sym3_congr (fun u v w => h d u v w hd) ha hb hc]
theorem sym4_add {α : Type} (f g : α → α → α → α → Int) (a b c d : α) : sym4 (fun u v w z => f u v w z + g u v w z) a b c d = sym4 f a b c d + sym4 g a b c d := by simp only [sym4, sym3_add]; omega
theorem sym4_sub {α : Type} (f g : α → α → α → α → Int) (a b c d : α) : sym4 (fun u v w z => f u v w z - g u v w z) a b c d = sym4 f a b c d - sym4 g a b c d := by simp only [sym4, sym3_sub]; omega
theorem sym4_smul {α : Type} (r : Int) (f : α → α → α → α → Int) (a b c d : α) : sym4 (fun u v w z => r * f u v w z) a b c d = r * sym4 f a b c d := by simp only [sym4, sym3_smul, Int.mul_add]
theorem sym4_const {α : Type} (r : Int) (a b c d : α) : sym4 (fun _ _ _ _ => r) a b c d = 24 * r := by simp only [sym4, sym3_const]; omega
theorem sym4_ext {α : Type} {f g : α → α → α → α → Int} (h : ∀ u v w z, f u v w z = g u v w z) (a b c d : α) : sym4 f a b c d = sym4 g a b c d := by
  simp only [sym4]
  rw [sym3_ext (h a), sym3_ext (h b), sym3_ext (h c), sym3_ext (h d)]
/-- neighbouring arguments can be exchanged -/
theorem sym4_perm {α : Type} (f : α → α → α → α → Int) (a b c d : α) :
    sym4 f b a c d = sym4 f a b c d ∧ sym4 f a c b d = sym4 f a b c d ∧ sym4 f a b d c = sym4 f a b c d := by
  simp only [sym4, sym3]; omega
theorem sym4_swap {α : Type} (f : α → α → α → α → Int) (a b c d : α) : sym4 (fun u v w z => f u v z w) a b c d = sym4 f a b c d := by
  simp only [sym4, sym3]; omega
theorem sym4_half {α : Type} (f : α → α → α → α → Int) (h : ∀ u v w z, f u v w z = f u v z w) (a b c d : α) : sym4 f a b c d = 2 * half4 f a b c d := by
  simp only [sym4, half4]
  rw [sym3_half (f a) (h a), sym3_half (f b) (h b), sym3_half (f c) (h c), sym3_half (f d) (h d)]; omega

theorem bs_ext {f g : Bool → Int} (h : ∀ b, f b = g b) : bs f = bs g := by simp only [bs, h]
theorem bs_smul (r : Int) (f : Bool → Int) : bs (fun b => r * f b) = r * bs f := by simp only [bs, Int.mul_add]
theorem sym3_bs {α : Type} (f : Bool → α → α → α → Int) (a b c : α) : sym3 (fun u v w => bs fun o => f o u v w) a b c = bs fun o => sym3 (f o) a b c := by simp only [bs, sym3_add]
theorem sym4_bs {α : Type} (f : Bool → α → α → α → α → Int) (a b c d : α) : sym4 (fun u v w z => bs fun o => f o u v w z) a b c d = bs fun o => sym4 (f o) a b c d := by simp only [bs, sym4_add]

theorem sq3_comm (T : List (List Nat)) (p : Nat → Nat) (g a b c g' a' b' c' : Nat) : sq3 T p g a b c g' a' b' c' = sq3 T p g' a' b' c' g a b c := lsum_ext (fun _ => Int.mul_comm _ _) T
theorem sq4_comm (T : List (List Nat)) (p : Nat → Nat) (g a b c d g' a' b' c' d' : Nat) : sq4 T p g a b c d g' a' b' c' d' = sq4 T p g' a' b' c' d' g a b c d := lsum_ext (fun _ => Int.mul_comm _ _) T

section
variable {ι κ : Type} (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat)
theorem T1_comm (w o : Bool) (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) : T1 x y c w o i0 i1 i2 j0 j1 j2 j3 = T1 x y c w o i0 i1 i2 j0 j1 j3 j2 := by
  unfold T1 t1
  rw [sq3_comm, sq3_comm (sel _ _)]
theorem T2_comm (o : Bool) (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) : T2 x y c o i0 i1 i2 j0 j1 j2 j3 = T2 x y c o i0 i2 i1 j0 j1 j2 j3 := by
  unfold T2 t2
  rw [sq4_comm, sq4_comm (sel _ _)]
theorem T3_comm (o : Bool) (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) : T3 x y c o i0 i2 i1 j0 j1 j2 j3 = T3 x y c o i0 i1 i2 j0 j1 j3 j2 := by
  unfold T3 t3
  rw [sq4_comm, sq4_comm (sel _ _)]
/-- The products are symmetric, so half of the orders are enough. -/
theorem H_half (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) : H x y c i0 i1 i2 j0 j1 j2 j3 =
    sym3 (fun i0 i1 _ => sym4 (E0 x y c i0 i1) j0 j1 j2 j3) i0 i1 i2 - 144 * cB
      - 2 * (bs (fun w => bs fun o => sym3 (fun i0 i1 i2 => half4 (T1 x y c w o i0 i1 i2) j0 j1 j2 j3) i0 i1 i2)
        + bs (fun o => half3 (fun i0 i1 i2 => sym4 (T2 x y c o i0 i1 i2) j0 j1 j2 j3) i0 i1 i2)
        + bs (fun o => half3 (fun i0 i1 i2 => sym4 (T3 x y c o i0 i1 i2) j0 j1 j2 j3) i0 i1 i2)) := by
  have e1 : ∀ w o, sym3 (fun i0 i1 i2 => sym4 (T1 x y c w o i0 i1 i2) j0 j1 j2 j3) i0 i1 i2 = 2 * sym3 (fun i0 i1 i2 => half4 (T1 x y c w o i0 i1 i2) j0 j1 j2 j3) i0 i1 i2 := by
    intro w o
    rw [← sym3_smul]
    exact sym3_ext (fun i0 i1 i2 => sym4_half _ (T1_comm x y c w o i0 i1 i2) _ _ _ _) _ _ _
  have e2 : ∀ o, sym3 (fun i0 i1 i2 => sym4 (T2 x y c o i0 i1 i2) j0 j1 j2 j3) i0 i1 i2 = 2 * half3 (fun i0 i1 i2 => sym4 (T2 x y c o i0 i1 i2) j0 j1 j2 j3) i0 i1 i2 := by
    intro o
    exact sym3_half _ (fun i0 i1 i2 => sym4_ext (T2_comm x y c o i0 i1 i2) _ _ _ _) _ _ _
  have e3 : ∀ o, sym3 (fun i0 i1 i2 => sym4 (T3 x y c o i0 i1 i2) j0 j1 j2 j3) i0 i1 i2 = 2 * half3 (fun i0 i1 i2 => sym4 (T3 x y c o i0 i1 i2) j0 j1 j2 j3) i0 i1 i2 := by
    intro o
    refine sym3_half _ (fun i0 i1 i2 => ?_) _ _ _
    rw [sym4_ext (T3_comm x y c o i0 i1 i2), sym4_swap]
  have e : ∀ i0 i1 i2, sym4 (G x y c i0 i1 i2) j0 j1 j2 j3 = sym4 (E0 x y c i0 i1) j0 j1 j2 j3 - 24 * cB
      - bs (fun w => bs fun o => sym4 (T1 x y c w o i0 i1 i2) j0 j1 j2 j3) - bs (fun o => sym4 (T2 x y c o i0 i1 i2) j0 j1 j2 j3) - bs (fun o => sym4 (T3 x y c o i0 i1 i2) j0 j1 j2 j3) := by
    intro i0 i1 i2
    show sym4 (fun j0 j1 j2 j3 => E0 x y c i0 i1 j0 j1 j2 j3 - cB - bs (fun w => bs fun o => T1 x y c w o i0 i1 i2 j0 j1 j2 j3) - bs (fun o => T2 x y c o i0 i1 i2 j0 j1 j2 j3)
      - bs (fun o => T3 x y c o i0 i1 i2 j0 j1 j2 j3)) j0 j1 j2 j3 = _
    rw [sym4_sub, sym4_sub, sym4_sub, sym4_sub, sym4_const,
      sym4_bs (fun w j0 j1 j2 j3 => bs fun o => T1 x y c w o i0 i1 i2 j0 j1 j2 j3), sym4_bs (fun o => T2 x y c o i0 i1 i2), sym4_bs (fun o => T3 x y c o i0 i1 i2)]
    rw [bs_ext fun w => sym4_bs (fun o => T1 x y c w o i0 i1 i2) j0 j1 j2 j3]
  unfold H
  rw [sym3_ext e, sym3_sub, sym3_sub, sym3_sub, sym3_sub, sym3_const, sym3_bs (fun w i0 i1 i2 => bs fun o => sym4 (T1 x y c w o i0 i1 i2) j0 j1 j2 j3),
    sym3_bs (fun o i0 i1 i2 => sym4 (T2 x y c o i0 i1 i2) j0 j1 j2 j3), sym3_bs (fun o i0 i1 i2 => sym4 (T3 x y c o i0 i1 i2) j0 j1 j2 j3), bs_ext e2, bs_ext e3,
    bs_ext fun w => (sym3_bs (fun o i0 i1 i2 => sym4 (T1 x y c w o i0 i1 i2) j0 j1 j2 j3) i0 i1 i2).trans (bs_ext (e1 w)), bs_ext fun w => bs_smul 2 _, bs_smul, bs_smul, bs_smul]
  omega
end
end BookCrossing.Flag
