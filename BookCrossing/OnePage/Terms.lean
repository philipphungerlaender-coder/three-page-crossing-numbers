import BookCrossing.OnePage.Table
/-! The terms of the inequality for one page. Four vertices `i0, …, i3` of the first part and four vertices `j0, …, j3` of the second part are given in some order,
and `g i j` tells whether the edge `i j` lies on the page. -/
namespace BookCrossing.OnePage
open BookCrossing

/-- the numbers of a certificate -/
structure Cert where
  /-- factor of the crossings -/
  A : Nat
  /-- the bound for the sum over all pages -/
  B : Nat
  /-- factor of the pairs of edges with a common vertex -/
  E : Nat
  /-- rows for two roots in each part, for the two cyclic orders of the roots -/
  t : Bool → T (List Nat) 4
  /-- for every cyclic order: the constant and the weights of the sixteen edges (positive and negative parts) -/
  dd : List Nat
  wp : List (List Nat)
  wn : List (List Nat)

/-! ## Cyclic order -/
/-- `x, y, z` are different and lie in this cyclic order -/
def cyc (x y z : Nat) : Bool := (Nat.blt x y && Nat.blt y z) || (Nat.blt y z && Nat.blt z x) || (Nat.blt z x && Nat.blt x y)
/-- four points in this cyclic order -/
def srt (r0 r1 r2 r3 : Nat) : Bool := cyc r0 r1 r2 && cyc r0 r2 r3
/-- gap between four points that contains `z` -/
def gap4 (r0 r1 r2 r3 z : Nat) : Nat := bif cyc r0 z r1 then 0 else bif cyc r1 z r2 then 1 else bif cyc r2 z r3 then 2 else 3
/-- number for the gaps `g, h` of two vertices; `b` tells which one comes first if they are in the same gap -/
def gg (g h : Nat) (b : Bool) : Nat :=
  bif Nat.beq g h then Nat.add (Nat.mul 2 g) (bif b then 0 else 1) else Nat.add 8 (Nat.add (Nat.mul 3 g) (bif Nat.blt h g then h else Nat.sub h 1))
/-- the point in front of the gap that contains `z` -/
def pre4 (r0 r1 r2 r3 z : Nat) : Nat := bif cyc r0 z r1 then r0 else bif cyc r1 z r2 then r1 else bif cyc r2 z r3 then r2 else r3
def gap44 (r0 r1 r2 r3 a b : Nat) : Nat := gg (gap4 r0 r1 r2 r3 a) (gap4 r0 r1 r2 r3 b) (cyc (pre4 r0 r1 r2 r3 a) a b)
/-- the chords `x y` and `u v` cross -/
def crs (x y u v : Nat) : Bool := cyc x u y != cyc x v y

/-! ## The terms -/
section
variable {ι κ : Type} (C : Cert) (x : ι → Nat) (y : κ → Nat) (g : ι → κ → Bool)
/-- the edges `i0 j0` and `i1 j1` lie on the page and cross -/
def T0 (i0 i1 : ι) (j0 j1 : κ) : Int := bif crs (x i0) (y j0) (x i1) (y j1) && (g i0 j0 && g i1 j1) then 1 else 0
/-- pairs of edges with a common vertex: `i0 j0` and `i0 j1` lie on the page, or `i0 j0` and `i1 j0` -/
def U0 (i0 i1 : ι) (j0 j1 : κ) : Int := (bif g i0 j0 && g i0 j1 then 1 else 0) + (bif g i0 j0 && g i1 j0 then 1 else 0)
/-- roots `i0, i1, j0, j1`; `w` tells whether `j0` or `i1` comes second in the cyclic order -/
def T1 (w : Bool) (i0 i1 i2 i3 : ι) (j0 j1 j2 j3 : κ) : Int :=
  bif srt (x i0) (bif w then y j0 else x i1) (bif w then x i1 else y j0) (y j1) then
    gram 5 5 (look 4 (C.t w) (bl [g i0 j0, g i0 j1, g i1 j0, g i1 j1]))
      (gap44 (x i0) (bif w then y j0 else x i1) (bif w then x i1 else y j0) (y j1) (x i2) (y j2)) (gap44 (x i0) (bif w then y j0 else x i1) (bif w then x i1 else y j0) (y j1) (x i3) (y j3))
      (bl [g i2 j0, g i2 j1, g i0 j2, g i1 j2, g i2 j2]) (bl [g i3 j0, g i3 j1, g i0 j3, g i1 j3, g i3 j3])
  else 0
/-- all squares -/
def SQ (i0 i1 i2 i3 : ι) (j0 j1 j2 j3 : κ) : Int := T1 C x y g false i0 i1 i2 i3 j0 j1 j2 j3 + T1 C x y g true i0 i1 i2 i3 j0 j1 j2 j3
/-- the part of the inequality that belongs to one page and one order of the names -/
def F (i0 i1 i2 i3 : ι) (j0 j1 j2 j3 : κ) : Int := (C.A : Int) * T0 x y g i0 i1 j0 j1 - C.E * U0 g i0 i1 j0 j1 - SQ C x y g i0 i1 i2 i3 j0 j1 j2 j3
end

/-! ## Sums over all orders of the names -/
/-- sum over the six orders of `a, b, c` -/
def sym3 {α : Type} (f : α → α → α → Int) (a b c : α) : Int := f a b c + f a c b + (f b a c + f b c a) + (f c a b + f c b a)
/-- sum over the 24 orders of `a, b, c, d` -/
def sym4 {α : Type} (f : α → α → α → α → Int) (a b c d : α) : Int := sym3 (f a) b c d + sym3 (f b) a c d + (sym3 (f c) a b d + sym3 (f d) a b c)

theorem sym3_congr {α : Type} {P : α → Prop} {f g : α → α → α → Int} (h : ∀ u v w, P u → P v → P w → f u v w = g u v w) {a b c : α} (ha : P a) (hb : P b) (hc : P c) :
    sym3 f a b c = sym3 g a b c := by
  simp only [sym3]
  rw [h a b c ha hb hc, h a c b ha hc hb, h b a c hb ha hc, h b c a hb hc ha, h c a b hc ha hb, h c b a hc hb ha]
theorem sym3_add {α : Type} (f g : α → α → α → Int) (a b c : α) : sym3 (fun u v w => f u v w + g u v w) a b c = sym3 f a b c + sym3 g a b c := by simp only [sym3]; omega
theorem sym3_sub {α : Type} (f g : α → α → α → Int) (a b c : α) : sym3 (fun u v w => f u v w - g u v w) a b c = sym3 f a b c - sym3 g a b c := by simp only [sym3]; omega
theorem sym3_smul {α : Type} (r : Int) (f : α → α → α → Int) (a b c : α) : sym3 (fun u v w => r * f u v w) a b c = r * sym3 f a b c := by simp only [sym3, Int.mul_add]
theorem sym3_const {α : Type} (r : Int) (a b c : α) : sym3 (fun _ _ _ => r) a b c = 6 * r := by simp only [sym3]; omega
theorem sym3_ext {α : Type} {f g : α → α → α → Int} (h : ∀ u v w, f u v w = g u v w) (a b c : α) : sym3 f a b c = sym3 g a b c := by simp only [sym3, h]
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
theorem sym4_lsum {α ρ : Type} (F : ρ → α → α → α → α → Int) (a b c d : α) : ∀ L : List ρ, sym4 (fun u v w z => lsum (fun r => F r u v w z) L) a b c d = lsum (fun r => sym4 (F r) a b c d) L
  | [] => by simp [sym4, sym3, lsum]
  | r :: L => by
    simp only [lsum]
    rw [sym4_add (F r) (fun u v w z => lsum (fun r => F r u v w z) L), sym4_lsum F a b c d L]
/-- sum over all orders of the names in both parts -/
def sym {α β : Type} (f : α → α → α → α → β → β → β → β → Int) (i0 i1 i2 i3 : α) (j0 j1 j2 j3 : β) : Int := sym4 (fun i0 i1 i2 i3 => sym4 (f i0 i1 i2 i3) j0 j1 j2 j3) i0 i1 i2 i3
theorem sym_add {α β : Type} (f g : α → α → α → α → β → β → β → β → Int) (i0 i1 i2 i3 : α) (j0 j1 j2 j3 : β) :
    sym (fun a b c d p q r s => f a b c d p q r s + g a b c d p q r s) i0 i1 i2 i3 j0 j1 j2 j3 = sym f i0 i1 i2 i3 j0 j1 j2 j3 + sym g i0 i1 i2 i3 j0 j1 j2 j3 := by
  unfold sym
  rw [← sym4_add]
  exact sym4_ext (fun _ _ _ _ => sym4_add _ _ _ _ _ _) _ _ _ _
theorem sym_sub {α β : Type} (f g : α → α → α → α → β → β → β → β → Int) (i0 i1 i2 i3 : α) (j0 j1 j2 j3 : β) :
    sym (fun a b c d p q r s => f a b c d p q r s - g a b c d p q r s) i0 i1 i2 i3 j0 j1 j2 j3 = sym f i0 i1 i2 i3 j0 j1 j2 j3 - sym g i0 i1 i2 i3 j0 j1 j2 j3 := by
  unfold sym
  rw [← sym4_sub]
  exact sym4_ext (fun _ _ _ _ => sym4_sub _ _ _ _ _ _) _ _ _ _
theorem sym_smul {α β : Type} (r : Int) (f : α → α → α → α → β → β → β → β → Int) (i0 i1 i2 i3 : α) (j0 j1 j2 j3 : β) :
    sym (fun a b c d p q u v => r * f a b c d p q u v) i0 i1 i2 i3 j0 j1 j2 j3 = r * sym f i0 i1 i2 i3 j0 j1 j2 j3 := by
  unfold sym
  rw [← sym4_smul]
  exact sym4_ext (fun _ _ _ _ => sym4_smul _ _ _ _ _ _) _ _ _ _
theorem sym_const {α β : Type} (r : Int) (i0 i1 i2 i3 : α) (j0 j1 j2 j3 : β) : sym (fun _ _ _ _ _ _ _ _ => r) i0 i1 i2 i3 j0 j1 j2 j3 = 576 * r := by
  unfold sym
  rw [sym4_ext (fun _ _ _ _ => sym4_const r j0 j1 j2 j3), sym4_const]; omega
theorem sym_lsum {α β ρ : Type} (F : ρ → α → α → α → α → β → β → β → β → Int) (L : List ρ) (i0 i1 i2 i3 : α) (j0 j1 j2 j3 : β) :
    sym (fun a b c d p q u v => lsum (fun r => F r a b c d p q u v) L) i0 i1 i2 i3 j0 j1 j2 j3 = lsum (fun r => sym (F r) i0 i1 i2 i3 j0 j1 j2 j3) L := by
  unfold sym
  rw [← sym4_lsum]
  exact sym4_ext (fun _ _ _ _ => sym4_lsum (fun r => F r _ _ _ _) _ _ _ _ L) _ _ _ _
end BookCrossing.OnePage
