import BookCrossing.Flag.Both
import BookCrossing.Flag.Steps
import BookCrossing.Flag.Tables
import BookCrossing.Flag.Config
import BookCrossing.Flag.Twice
/-! For fixed positions of the seven vertices and fixed pages of the edges `8, …, 11`, one evaluation in the kernel proves the inequality for all `3 ^ 8` choices of the other pages. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

/-- number of the variable for the edge between `i` and `j` -/
def ed (i j : Nat) : Nat := ent edL (Nat.add (Nat.mul 4 i) j)
def cf (f : Nat → Nat) (i j : Nat) : Nat := f (ed i j)
/-- the values of the variables `8, …, 11` -/
def env (a b c d : Nat) : Nat → Nat := ent [0, 0, 0, 0, 0, 0, 0, 0, a, b, c, d]
noncomputable def gt1 (w : Bool) : List (List (List (List Nat))) := bif w then gtab1b else gtab1a
/-- entry of a table with four indices -/
noncomputable def ix4 (L : List (List (List (List (List Step))))) (a b c d : Nat) : List Step := ix [] (ix [] (ix [] (ix [] L a) b) c) d

def bsN (f : Bool → Nat) : Nat := Nat.add (f false) (f true)
def sym3N (f : Nat → Nat → Nat → Nat) (a b c : Nat) : Nat := Nat.add (Nat.add (Nat.add (f a b c) (f a c b)) (Nat.add (f b a c) (f b c a))) (Nat.add (f c a b) (f c b a))
def half3N (f : Nat → Nat → Nat → Nat) (a b c : Nat) : Nat := Nat.add (Nat.add (f a b c) (f b a c)) (f c a b)
def sym4N (f : Nat → Nat → Nat → Nat → Nat) : Nat := Nat.add (Nat.add (sym3N (f 0) 1 2 3) (sym3N (f 1) 0 2 3)) (Nat.add (sym3N (f 2) 0 1 3) (sym3N (f 3) 0 1 2))
def half4N (f : Nat → Nat → Nat → Nat → Nat) : Nat := Nat.add (Nat.add (half3N (f 0) 1 2 3) (half3N (f 1) 0 2 3)) (Nat.add (half3N (f 2) 0 1 3) (half3N (f 3) 0 1 2))
section
variable (x y v : Nat → Nat)
def n0 (i0 i1 j0 j1 : Nat) : Nat := M0 (x i0) (y j0) (x i1) (y j1) (ed i0 j0) (ed i1 j1) v
def nP (i0 j0 j1 : Nat) : Nat := M0 0 2 1 3 (ed i0 j0) (ed i0 j1) v
def nQ (i0 i1 j0 j1 j2 j3 : Nat) : Nat := MM (ed i0 j0) (ed i0 j1) (ed i1 j2) (ed i1 j3) v
noncomputable def n1 (w o : Bool) (i0 i1 i2 j0 j1 j2 j3 : Nat) : Nat :=
  M1 (ix4 sch1 i0 i1 j2 j3) (gt1 w) o (x i0) (x i1) (bif w then y j0 else x i2) (bif w then x i2 else y j0) (y j1) (y j2) (y j3)
    (ed i0 j0) (ed i0 j1) (ed i1 j0) (ed i1 j1) (ed i2 j0) (ed i2 j1) v
noncomputable def n2 (o : Bool) (i0 _i1 _i2 j0 j1 j2 j3 : Nat) : Nat :=
  M2 (ix4 sch2 i0 j0 j1 j2) gtab2 o (x i0) (y j0) (y j1) (y j2) (y j3) (x _i1) (x _i2) (ed i0 j0) (ed i0 j1) (ed i0 j2) (ed i0 j3) v
noncomputable def n3' (i0 i1 i2 j0 j1 j2 j3 : Nat) : Nat :=
  M3 (ix4 sch3 i0 j0 j1 j2) gsA gsB (x i0) (y j0) (y j1) (x i1) (y j2) (x i2) (y j3) (ed i0 j0) (ed i0 j1) (ed i1 j3) (ed i2 j2) v
/-- the numbers by which all digits of `n1`, `n2`, `n3'` are too large -/
def c1 (w o : Bool) (i0 i1 i2 j0 j1 _j2 _j3 : Nat) : Nat := bif srt o (x i0) (x i1) (bif w then y j0 else x i2) (bif w then x i2 else y j0) (y j1) then Nat.mul 2 Kg else 0
def c2 (o : Bool) (i0 _i1 _i2 j0 j1 j2 j3 : Nat) : Nat := bif srt o (x i0) (y j0) (y j1) (y j2) (y j3) then Nat.mul 2 Kg else 0
def c3 (i0 _i1 _i2 j0 j1 _j2 _j3 : Nat) : Nat := bif cy false (x i0) (y j0) (y j1) then Nat.mul 4 Kg else 0
/-- half of the sum of the three kinds of terms over all orders -/
def nT (F1 : Bool → Bool → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (F2 : Bool → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (F3 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) : Nat :=
  Nat.add (Nat.add (bsN fun w => bsN fun o => sym3N (fun i0 i1 i2 => half4N (F1 w o i0 i1 i2)) 0 1 2) (bsN fun o => half3N (fun i0 i1 i2 => sym4N (F2 o i0 i1 i2)) 0 1 2))
    (half3N (fun i0 i1 i2 => sym4N (F3 i0 i1 i2)) 0 1 2)
/-- The values of `H` for all choices of the pages of eight edges are the digits of the difference `ZP - ZN`. -/
noncomputable def ZP : Nat :=
  Nat.add (Nat.add (Nat.mul cA (sym3N (fun i0 i1 _ => sym4N fun j0 j1 _ _ => n0 x y v i0 i1 j0 j1) 0 1 2)) (Nat.mul cP (sym3N (fun i0 _ _ => sym4N fun j0 j1 _ _ => nP v i0 j0 j1) 0 1 2)))
    (Nat.mul 2 (Nat.mul (nT (c1 x y) (c2 x y) (c3 x y)) (ones 48 8)))
noncomputable def ZN : Nat :=
  Nat.add (Nat.add (Nat.mul (Nat.mul 144 cB) (ones 48 8)) (Nat.mul cQ (sym3N (fun i0 i1 _ => sym4N (nQ v i0 i1)) 0 1 2)))
    (Nat.mul 2 (nT (n1 x y v) (n2 x y v) (n3' x y v)))
noncomputable def okS : Bool := okN (Nat.mul (Nat.pow 2 47) (ones 48 8)) (Nat.sub (Nat.add (ZP x y v) (Nat.mul (Nat.pow 2 47) (ones 48 8))) (ZN x y v))
end
/-- the first page different from 0 is 1 -/
def nrm : List Nat → Bool
  | [] => true
  | c :: L => bif Nat.beq c 0 then nrm L else Nat.beq c 1
/-- the check for the pages `0, b, c, d` of the edges `8, …, 11`; the pages are named in the order of their first occurrence -/
noncomputable def okV (x y : Nat → Nat) (b c d : Nat) : Bool := !(nrm [b, c, d]) || okS x y (env 0 b c d)
/-- the gaps for the opposite direction have the numbers `rfl12` -/
def rOK (x y : Nat → Nat) : Bool :=
  [0, 1, 2].all fun i0 => [0, 1, 2].all fun i1 => [0, 1, 2, 3].all fun j0 => [0, 1, 2, 3].all fun j1 => [0, 1, 2, 3].all fun j2 =>
    (Nat.beq i0 i1 || (Nat.beq j0 j1 || (Nat.beq j0 j2 || Nat.beq j1 j2))) || (!(cy false (x i0) (y j0) (y j1)) ||
      Nat.beq (gap33 true (x i0) (y j1) (y j0) (x i1) (y j2)) (rfl12 (gap33 false (x i0) (y j0) (y j1) (x i1) (y j2))))

/-! ## The digits -/
def P3 (a b c : Nat) : Prop := a < 3 ∧ b < 3 ∧ c < 3 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c
def P4 (a b c d : Nat) : Prop := a < 4 ∧ b < 4 ∧ c < 4 ∧ d < 4 ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
instance (a b c : Nat) : Decidable (P3 a b c) := by unfold P3; infer_instance
instance (a b c d : Nat) : Decidable (P4 a b c d) := by unfold P4; infer_instance
theorem sym3_P {f g : Nat → Nat → Nat → Int} (h : ∀ a b c, P3 a b c → f a b c = g a b c) : sym3 f 0 1 2 = sym3 g 0 1 2 := by
  simp only [sym3]
  rw [h 0 1 2 (by decide), h 0 2 1 (by decide), h 1 0 2 (by decide), h 1 2 0 (by decide), h 2 0 1 (by decide), h 2 1 0 (by decide)]
theorem half3_P {f g : Nat → Nat → Nat → Int} (h : ∀ a b c, P3 a b c → b < c → f a b c = g a b c) : half3 f 0 1 2 = half3 g 0 1 2 := by
  simp only [half3]
  rw [h 0 1 2 (by decide) (by decide), h 1 0 2 (by decide) (by decide), h 2 0 1 (by decide) (by decide)]
theorem sym4_P {f g : Nat → Nat → Nat → Nat → Int} (h : ∀ a b c d, P4 a b c d → f a b c d = g a b c d) : sym4 f 0 1 2 3 = sym4 g 0 1 2 3 := by
  simp only [sym4, sym3]
  rw [h 0 1 2 3 (by decide), h 0 1 3 2 (by decide), h 0 2 1 3 (by decide), h 0 2 3 1 (by decide), h 0 3 1 2 (by decide), h 0 3 2 1 (by decide),
    h 1 0 2 3 (by decide), h 1 0 3 2 (by decide), h 1 2 0 3 (by decide), h 1 2 3 0 (by decide), h 1 3 0 2 (by decide), h 1 3 2 0 (by decide),
    h 2 0 1 3 (by decide), h 2 0 3 1 (by decide), h 2 1 0 3 (by decide), h 2 1 3 0 (by decide), h 2 3 0 1 (by decide), h 2 3 1 0 (by decide),
    h 3 0 1 2 (by decide), h 3 0 2 1 (by decide), h 3 1 0 2 (by decide), h 3 1 2 0 (by decide), h 3 2 0 1 (by decide), h 3 2 1 0 (by decide)]
theorem half4_P {f g : Nat → Nat → Nat → Nat → Int} (h : ∀ a b c d, P4 a b c d → c < d → f a b c d = g a b c d) : half4 f 0 1 2 3 = half4 g 0 1 2 3 := by
  simp only [half4, half3]
  rw [h 0 1 2 3 (by decide) (by decide), h 0 2 1 3 (by decide) (by decide), h 0 3 1 2 (by decide) (by decide), h 1 0 2 3 (by decide) (by decide), h 1 2 0 3 (by decide) (by decide), h 1 3 0 2 (by decide) (by decide),
    h 2 0 1 3 (by decide) (by decide), h 2 1 0 3 (by decide) (by decide), h 2 3 0 1 (by decide) (by decide), h 3 0 1 2 (by decide) (by decide), h 3 1 0 2 (by decide) (by decide), h 3 2 0 1 (by decide) (by decide)]

/-- the sum over all choices of eight pages -/
def S (v : Nat → Nat) (F : (Nat → Nat) → Int) : Int := PS (down 12) F v
theorem PS_fixed (d : Nat) (hd : 8 ≤ d) (F : (Nat → Nat) → Int) (v : Nat → Nat) : PS (down (d + 1)) F v = PS (down d) F v := by
  have hu : upd v d (v d) = v := by
    funext i; simp only [upd]; split
    · rename_i h; rw [h]
    · rfl
  have hb : Nat.blt d 8 = false := by
    cases h : Nat.blt d 8
    · rfl
    · have := Nat.le_of_ble_eq_true h; omega
  show st d (v d) (fun x => PS (down d) F (upd v d x)) = _
  unfold st
  rw [hb]
  show PS (down d) F (upd v d (v d)) = _
  rw [hu]
/-- the variables `8, …, 11` are fixed -/
theorem S_eq (v : Nat → Nat) (F : (Nat → Nat) → Int) : S v F = PS (down 8) F v := by
  unfold S
  rw [PS_fixed 11 (by decide), PS_fixed 10 (by decide), PS_fixed 9 (by decide), PS_fixed 8 (by decide)]

section
variable (v : Nat → Nat)
theorem S_add (F K : (Nat → Nat) → Int) : S v (fun f => F f + K f) = S v F + S v K := PS_add _ _ _ _
theorem S_smul (r : Int) (F : (Nat → Nat) → Int) : S v (fun f => r * F f) = r * S v F := PS_smul _ _ _ _
theorem S_sub (F K : (Nat → Nat) → Int) : S v (fun f => F f - K f) = S v F - S v K := by
  have h1 := S_add v F fun f => (-1) * K f
  rw [S_smul] at h1
  have h2 : (fun f => F f - K f) = fun f => F f + (-1) * K f := by funext f; omega
  rw [h2, h1]; omega
theorem PS_const_arg (r : Int) : ∀ (L : List Nat) (f f' : Nat → Nat), PS L (fun _ => r) f = PS L (fun _ => r) f'
  | [], _, _ => rfl
  | e :: L, f, f' => by
    simp only [PS]
    have h : ∀ g, (fun x => PS L (fun _ => r) (upd g e x)) = fun _ => PS L (fun _ => r) f := fun g => funext fun x => PS_const_arg r L _ _
    rw [h f, h f']; exact st_const _ _ _ _
theorem S_const (r : Int) : S v (fun _ => r) = r * Int.ofNat (ones 48 8) := by
  have h1 := S_smul v r fun _ => 1
  have h2 := pack_eq_PS 8 (fun _ => 1) (Nat.le_refl 8)
  rw [pack_ones, PS_const_arg _ _ _ v] at h2
  have h3 : S v (fun _ => 1) = Int.ofNat (ones 48 8) := by rw [S_eq]; exact h2.symm
  rw [h3] at h1
  simpa using h1
theorem S_bs (F : Bool → (Nat → Nat) → Int) : S v (fun f => bs fun o => F o f) = bs fun o => S v (F o) := by simp only [bs, S_add]
theorem S_sym3 {α : Type} (F : α → α → α → (Nat → Nat) → Int) (a b c : α) : S v (fun f => sym3 (fun p q r => F p q r f) a b c) = sym3 (fun p q r => S v (F p q r)) a b c := by
  simp only [sym3, S_add]
theorem S_half3 {α : Type} (F : α → α → α → (Nat → Nat) → Int) (a b c : α) : S v (fun f => half3 (fun p q r => F p q r f) a b c) = half3 (fun p q r => S v (F p q r)) a b c := by
  simp only [half3, S_add]
theorem S_sym4 {α : Type} (F : α → α → α → α → (Nat → Nat) → Int) (a b c d : α) : S v (fun f => sym4 (fun p q r s => F p q r s f) a b c d) = sym4 (fun p q r s => S v (F p q r s)) a b c d := by
  simp only [sym4, sym3, S_add]
theorem S_half4 {α : Type} (F : α → α → α → α → (Nat → Nat) → Int) (a b c d : α) : S v (fun f => half4 (fun p q r s => F p q r s f) a b c d) = half4 (fun p q r s => S v (F p q r s)) a b c d := by
  simp only [half4, half3, S_add]
end

/-! ### Every term uses every edge at most once -/
def three : List Nat := [0, 1, 2]
def four : List Nat := [0, 1, 2, 3]
theorem mem_threeL {a : Nat} (h : a < 3) : a ∈ three := by
  have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  simpa [three] using this
theorem mem_fourL {a : Nat} (h : a < 4) : a ∈ four := by
  have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  simpa [four] using this
theorem all34 (p : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (h : (three.all fun i0 => three.all fun i1 => three.all fun i2 => four.all fun j0 => four.all fun j1 => four.all fun j2 => four.all fun j3 =>
      !(decide (P3 i0 i1 i2) && decide (P4 j0 j1 j2 j3)) || p i0 i1 i2 j0 j1 j2 j3) = true) {i0 i1 i2 j0 j1 j2 j3 : Nat} (hi : P3 i0 i1 i2) (hj : P4 j0 j1 j2 j3) : p i0 i1 i2 j0 j1 j2 j3 = true := by
  have h0 := List.all_eq_true.1 h i0 (mem_threeL hi.1)
  have h1 := List.all_eq_true.1 h0 i1 (mem_threeL hi.2.1)
  have h2 := List.all_eq_true.1 h1 i2 (mem_threeL hi.2.2.1)
  have h3 := List.all_eq_true.1 h2 j0 (mem_fourL hj.1)
  have h4 := List.all_eq_true.1 h3 j1 (mem_fourL hj.2.1)
  have h5 := List.all_eq_true.1 h4 j2 (mem_fourL hj.2.2.1)
  have h6 := List.all_eq_true.1 h5 j3 (mem_fourL hj.2.2.2.1)
  rw [decide_eq_true hi, decide_eq_true hj] at h6
  simpa using h6
section
variable {i0 i1 i2 j0 j1 j2 j3 : Nat} (hi : P3 i0 i1 i2) (hj : P4 j0 j1 j2 j3)
include hi hj
theorem perm0 : ed i0 j0 ≠ ed i1 j1 ∧ (down 12).Perm (((down 12).filter fun i => !(Nat.beq i (ed i0 j0) || Nat.beq i (ed i1 j1))) ++ [ed i0 j0, ed i1 j1]) := by
  have h := all34 (fun i0 i1 _ j0 j1 _ _ => !(Nat.beq (ed i0 j0) (ed i1 j1)) && (down 12).isPerm (((down 12).filter fun i => !(Nat.beq i (ed i0 j0) || Nat.beq i (ed i1 j1))) ++ [ed i0 j0, ed i1 j1]))
    (by decide +kernel) hi hj
  rw [Bool.and_eq_true] at h
  refine ⟨fun e => ?_, List.isPerm_iff.1 h.2⟩
  have := h.1
  rw [e, Nat.beq_refl] at this
  exact Bool.noConfusion this
theorem permP : ed i0 j0 ≠ ed i0 j1 ∧ (down 12).Perm (((down 12).filter fun i => !(Nat.beq i (ed i0 j0) || Nat.beq i (ed i0 j1))) ++ [ed i0 j0, ed i0 j1]) := by
  have h := all34 (fun i0 _ _ j0 j1 _ _ => !(Nat.beq (ed i0 j0) (ed i0 j1)) && (down 12).isPerm (((down 12).filter fun i => !(Nat.beq i (ed i0 j0) || Nat.beq i (ed i0 j1))) ++ [ed i0 j0, ed i0 j1]))
    (by decide +kernel) hi hj
  rw [Bool.and_eq_true] at h
  refine ⟨fun e => ?_, List.isPerm_iff.1 h.2⟩
  have := h.1
  rw [e, Nat.beq_refl] at this
  exact Bool.noConfusion this
theorem permQ : [ed i0 j0, ed i0 j1, ed i1 j2, ed i1 j3].Nodup ∧ (down 12).Perm (((down 12).filter fun i => !((Nat.beq i (ed i0 j0) || Nat.beq i (ed i0 j1)) || (Nat.beq i (ed i1 j2) || Nat.beq i (ed i1 j3)))) ++ [ed i0 j0, ed i0 j1, ed i1 j2, ed i1 j3]) := by
  have h := all34 (fun i0 i1 _ j0 j1 j2 j3 => decide ([ed i0 j0, ed i0 j1, ed i1 j2, ed i1 j3].Nodup) &&
    (down 12).isPerm (((down 12).filter fun i => !((Nat.beq i (ed i0 j0) || Nat.beq i (ed i0 j1)) || (Nat.beq i (ed i1 j2) || Nat.beq i (ed i1 j3)))) ++ [ed i0 j0, ed i0 j1, ed i1 j2, ed i1 j3]))
    (by decide +kernel) hi hj
  rw [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1, List.isPerm_iff.1 h.2⟩
theorem perm1 : (down 12).Perm [ed i0 j0, ed i0 j1, ed i1 j0, ed i1 j1, ed i2 j0, ed i2 j1, ed i0 j2, ed i1 j2, ed i2 j2, ed i0 j3, ed i1 j3, ed i2 j3] :=
  List.isPerm_iff.1 (all34 (fun i0 i1 i2 j0 j1 j2 j3 => (down 12).isPerm [ed i0 j0, ed i0 j1, ed i1 j0, ed i1 j1, ed i2 j0, ed i2 j1, ed i0 j2, ed i1 j2, ed i2 j2, ed i0 j3, ed i1 j3, ed i2 j3]) (by decide +kernel) hi hj)
theorem perm2 : (down 12).Perm [ed i0 j0, ed i0 j1, ed i0 j2, ed i0 j3, ed i1 j0, ed i1 j1, ed i1 j2, ed i1 j3, ed i2 j0, ed i2 j1, ed i2 j2, ed i2 j3] :=
  List.isPerm_iff.1 (all34 (fun i0 i1 i2 j0 j1 j2 j3 => (down 12).isPerm [ed i0 j0, ed i0 j1, ed i0 j2, ed i0 j3, ed i1 j0, ed i1 j1, ed i1 j2, ed i1 j3, ed i2 j0, ed i2 j1, ed i2 j2, ed i2 j3]) (by decide +kernel) hi hj)
theorem perm3 : (down 12).Perm [ed i1 j3, ed i2 j2, ed i0 j0, ed i0 j1, ed i1 j0, ed i1 j1, ed i0 j2, ed i1 j2, ed i2 j0, ed i2 j1, ed i0 j3, ed i2 j3] :=
  List.isPerm_iff.1 (all34 (fun i0 i1 i2 j0 j1 j2 j3 => (down 12).isPerm [ed i1 j3, ed i2 j2, ed i0 j0, ed i0 j1, ed i1 j0, ed i1 j1, ed i0 j2, ed i1 j2, ed i2 j0, ed i2 j1, ed i0 j3, ed i2 j3]) (by decide +kernel) hi hj)
/-! ### The lists of steps are correct -/
theorem step1 (h : j2 < j3) : okSched 6 [ed i2 j3, ed i1 j3, ed i0 j3, ed i2 j2, ed i1 j2, ed i0 j2] (ix4 sch1 i0 i1 j2 j3) = true := by
  have h1 := all34 (fun i0 i1 i2 _ _ j2 j3 => !(Nat.blt j2 j3) || okSched 6 [ed i2 j3, ed i1 j3, ed i0 j3, ed i2 j2, ed i1 j2, ed i0 j2] (ix4 sch1 i0 i1 j2 j3)) (by decide +kernel) hi hj
  rwa [blt_true.2 h, Bool.not_true, Bool.false_or] at h1
theorem step2 (h : i1 < i2) : okSched 8 [ed i2 j3, ed i2 j2, ed i2 j1, ed i2 j0, ed i1 j3, ed i1 j2, ed i1 j1, ed i1 j0] (ix4 sch2 i0 j0 j1 j2) = true := by
  have h1 := all34 (fun i0 i1 i2 j0 j1 j2 j3 => !(Nat.blt i1 i2) || okSched 8 [ed i2 j3, ed i2 j2, ed i2 j1, ed i2 j0, ed i1 j3, ed i1 j2, ed i1 j1, ed i1 j0] (ix4 sch2 i0 j0 j1 j2)) (by decide +kernel) hi hj
  rwa [blt_true.2 h, Bool.not_true, Bool.false_or] at h1
theorem step3 (h : i1 < i2) : okSched 8 [ed i2 j3, ed i0 j3, ed i2 j1, ed i2 j0, ed i1 j2, ed i0 j2, ed i1 j1, ed i1 j0] (ix4 sch3 i0 j0 j1 j2) = true := by
  have h1 := all34 (fun i0 i1 i2 j0 j1 j2 j3 => !(Nat.blt i1 i2) || okSched 8 [ed i2 j3, ed i0 j3, ed i2 j1, ed i2 j0, ed i1 j2, ed i0 j2, ed i1 j1, ed i1 j0] (ix4 sch3 i0 j0 j1 j2)) (by decide +kernel) hi hj
  rwa [blt_true.2 h, Bool.not_true, Bool.false_or] at h1
theorem rOK_spec {x y : Nat → Nat} (h : rOK x y = true) (hc : cy false (x i0) (y j0) (y j1) = true) : gap33 true (x i0) (y j1) (y j0) (x i1) (y j2) = rfl12 (gap33 false (x i0) (y j0) (y j1) (x i1) (y j2)) := by
  have h0 := List.all_eq_true.1 h i0 (mem_threeL hi.1)
  have h1 := List.all_eq_true.1 h0 i1 (mem_threeL hi.2.1)
  have h2 := List.all_eq_true.1 h1 j0 (mem_fourL hj.1)
  have h3 := List.all_eq_true.1 h2 j1 (mem_fourL hj.2.1)
  have h4 := List.all_eq_true.1 h3 j2 (mem_fourL hj.2.2.1)
  rw [beq_ne hi.2.2.2.1, beq_ne hj.2.2.2.2.1, beq_ne hj.2.2.2.2.2.1, beq_ne hj.2.2.2.2.2.2.2.1, hc] at h4
  exact Nat.eq_of_beq_eq_true h4
end

/-! ### Number of rows -/
/-- every table in the list has at most `m` rows -/
def len (m : Nat) (T : List (List (List Nat))) : Bool := T.all fun A => Nat.ble A.length m
theorem gl_all {α : Type} (P : α → Prop) (d : α) (hd : P d) : ∀ (T : List α) (k : Nat), (∀ A, A ∈ T → P A) → P (gl d T k)
  | [], _, _ => hd
  | A :: _, 0, h => h A (List.mem_cons_self)
  | _ :: T, k + 1, h => gl_all P d hd T k fun A hA => h A (List.mem_cons_of_mem _ hA)
theorem gl_len {m : Nat} {T : List (List (List Nat))} (h : len m T = true) (k : Nat) : (gl [] T k).length ≤ m :=
  gl_all (fun A => A.length ≤ m) [] (Nat.zero_le _) T k fun A hA => Nat.le_of_ble_eq_true (List.all_eq_true.1 h A hA)
theorem tab1_len : ∀ w, (tab1 w).all (len 36) = true := by decide +kernel
theorem tab2_len : len 140 tab2 = true := by decide +kernel
theorem tab3_len : len 432 tab3 = true := by decide +kernel
theorem tab1_len' (w : Bool) (i j : Nat) : (gl [] (gl [] (tab1 w) i) j).length ≤ 36 := by
  have h : len 36 (gl [] (tab1 w) i) = true :=
    gl_all (fun A => len 36 A = true) [] rfl (tab1 w) _ fun A hA => List.all_eq_true.1 (tab1_len w) A hA
  exact gl_len h _
theorem gt1_eq (w : Bool) : gt1 w = (tab1 w).map fun l => l.map gt3 := by
  cases w
  · exact gtab1a_eq
  · exact gtab1b_eq

section
variable (x y v : Nat → Nat) (hv : ∀ e, v e < 3)
include hv
theorem S_T0 {i0 i1 i2 j0 j1 j2 j3 : Nat} (hi : P3 i0 i1 i2) (hj : P4 j0 j1 j2 j3) : S v (fun f => T0 x y (cf f) i0 i1 j0 j1) = (n0 x y v i0 i1 j0 j1 : Int) :=
  (M0_eq v hv (x i0) (y j0) (x i1) (y j1) _ _ (perm0 hi hj).1 (perm0 hi hj).2).symm
theorem S_Pa {i0 i1 i2 j0 j1 j2 j3 : Nat} (hi : P3 i0 i1 i2) (hj : P4 j0 j1 j2 j3) : S v (fun f => Pa (cf f) i0 j0 j1) = (nP v i0 j0 j1 : Int) :=
  (M0_eq v hv 0 2 1 3 _ _ (permP hi hj).1 (permP hi hj).2).symm
theorem S_Pp {i0 i1 i2 j0 j1 j2 j3 : Nat} (hi : P3 i0 i1 i2) (hj : P4 j0 j1 j2 j3) : S v (fun f => Pp (cf f) i0 i1 j0 j1 j2 j3) = (nQ v i0 i1 j0 j1 j2 j3 : Int) :=
  (MM_eq v hv _ _ _ _ (permQ hi hj).1 (permQ hi hj).2).symm
omit hv in
theorem off_eq (F : (Nat → Nat) → Int) (b : Bool) (k : Nat) (n : Int) (h : n = PS (down 12) (fun f => F f + bif b then (k : Int) * (Kg : Int) else 0) v) :
    S v F = n - ((bif b then Nat.mul k Kg else 0 : Nat) : Int) * Int.ofNat (ones 48 8) := by
  have h1 : (bif b then (k : Int) * (Kg : Int) else 0) = ((bif b then Nat.mul k Kg else 0 : Nat) : Int) := by
    cases b
    · rfl
    · exact (Int.natCast_mul k Kg).symm
  rw [h, h1]
  have h2 := S_add v F fun _ => ((bif b then Nat.mul k Kg else 0 : Nat) : Int)
  rw [S_const] at h2
  unfold S at *
  rw [h2]; omega
theorem S_T1 (w o : Bool) {i0 i1 i2 j0 j1 j2 j3 : Nat} (hi : P3 i0 i1 i2) (hj : P4 j0 j1 j2 j3) (h : j2 < j3) :
    S v (fun f => T1 x y (cf f) w o i0 i1 i2 j0 j1 j2 j3) = (n1 x y v w o i0 i1 i2 j0 j1 j2 j3 : Int) - (c1 x y w o i0 i1 i2 j0 j1 j2 j3 : Int) * Int.ofNat (ones 48 8) := by
  have h1 := M1_eq v hv (tab1 w) (fun i j => Nat.le_trans (tab1_len' w i j) (by decide)) _ o (x i0) (x i1) (bif w then y j0 else x i2) (bif w then x i2 else y j0) (y j1) (y j2) (y j3) _ _ _ _ _ _ _ _ _ _ _ _
    (step1 hi hj h) (perm1 hi hj)
  rw [← gt1_eq] at h1
  exact off_eq v _ _ 2 _ h1
theorem S_T2 (o : Bool) {i0 i1 i2 j0 j1 j2 j3 : Nat} (hi : P3 i0 i1 i2) (hj : P4 j0 j1 j2 j3) (h : i1 < i2) :
    S v (fun f => T2 x y (cf f) o i0 i1 i2 j0 j1 j2 j3) = (n2 x y v o i0 i1 i2 j0 j1 j2 j3 : Int) - (c2 x y o i0 i1 i2 j0 j1 j2 j3 : Int) * Int.ofNat (ones 48 8) := by
  have h1 := M2_eq v hv tab2 (fun i => Nat.le_trans (gl_len tab2_len i) (by decide)) _ o (x i0) (y j0) (y j1) (y j2) (y j3) (x i1) (x i2) _ _ _ _ _ _ _ _ _ _ _ _ (step2 hi hj h) (perm2 hi hj)
  rw [← gtab2_eq] at h1
  exact off_eq v _ _ 2 _ h1
theorem S_T3 (hr : rOK x y = true) {i0 i1 i2 j0 j1 j2 j3 : Nat} (hi : P3 i0 i1 i2) (hj : P4 j0 j1 j2 j3) (h : i1 < i2) :
    S v (fun f => T3 x y (cf f) false i0 i1 i2 j0 j1 j2 j3 + T3 x y (cf f) true i0 i1 i2 j1 j0 j2 j3) = (n3' x y v i0 i1 i2 j0 j1 j2 j3 : Int) - (c3 x y i0 i1 i2 j0 j1 j2 j3 : Int) * Int.ofNat (ones 48 8) := by
  have hi' : P3 i0 i2 i1 := ⟨hi.1, hi.2.2.1, hi.2.1, hi.2.2.2.2.1, hi.2.2.2.1, fun e => hi.2.2.2.2.2 e.symm⟩
  have hj' : P4 j0 j1 j3 j2 := ⟨hj.1, hj.2.1, hj.2.2.2.1, hj.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1, fun e => hj.2.2.2.2.2.2.2.2.2 e.symm⟩
  have h1 := M3_eq v hv tab3 (fun i => Nat.le_trans (gl_len tab3_len i) (by decide)) _ (x i0) (y j0) (y j1) (x i1) (y j2) (x i2) (y j3) _ _ _ _ _ _ _ _ _ _ _ _ (step3 hi hj h) (perm3 hi hj)
    fun hc => ⟨rOK_spec hi hj hr hc, rOK_spec hi' hj' hr hc⟩
  rw [show gl [] tab3 0 = dd_0 from rfl, show gl [] tab3 1 = dd_1 from rfl, ← gsA_eq, ← gsB_eq] at h1
  exact off_eq v _ _ 4 _ h1

omit hv in
theorem bsN_cast (f : Bool → Nat) : ((bsN f : Nat) : Int) = bs fun o => (f o : Int) := addN_cast _ _
omit hv in
theorem sym3N_cast (f : Nat → Nat → Nat → Nat) (a b c : Nat) : ((sym3N f a b c : Nat) : Int) = sym3 (fun a b c => (f a b c : Int)) a b c := by simp only [sym3N, addN_cast, sym3]
omit hv in
theorem half3N_cast (f : Nat → Nat → Nat → Nat) (a b c : Nat) : ((half3N f a b c : Nat) : Int) = half3 (fun a b c => (f a b c : Int)) a b c := by simp only [half3N, addN_cast, half3]
omit hv in
theorem sym4N_cast (f : Nat → Nat → Nat → Nat → Nat) : ((sym4N f : Nat) : Int) = sym4 (fun a b c d => (f a b c d : Int)) 0 1 2 3 := by simp only [sym4N, addN_cast, sym3N_cast, sym4]
omit hv in
theorem half4N_cast (f : Nat → Nat → Nat → Nat → Nat) : ((half4N f : Nat) : Int) = half4 (fun a b c d => (f a b c d : Int)) 0 1 2 3 := by simp only [half4N, addN_cast, half3N_cast, half4]
/-! ### Linear combinations -/
omit hv in
theorem sym3_lin {α : Type} (f g : α → α → α → Int) (o : Int) (a b c : α) : sym3 (fun p q r => f p q r - g p q r * o) a b c = sym3 f a b c - sym3 g a b c * o := by simp only [sym3, Int.add_mul]; omega
omit hv in
theorem half3_lin {α : Type} (f g : α → α → α → Int) (o : Int) (a b c : α) : half3 (fun p q r => f p q r - g p q r * o) a b c = half3 f a b c - half3 g a b c * o := by simp only [half3, Int.add_mul]; omega
omit hv in
theorem sym4_lin {α : Type} (f g : α → α → α → α → Int) (o : Int) (a b c d : α) : sym4 (fun p q r s => f p q r s - g p q r s * o) a b c d = sym4 f a b c d - sym4 g a b c d * o := by simp only [sym4, sym3_lin, Int.add_mul]; omega
omit hv in
theorem half4_lin {α : Type} (f g : α → α → α → α → Int) (o : Int) (a b c d : α) : half4 (fun p q r s => f p q r s - g p q r s * o) a b c d = half4 f a b c d - half4 g a b c d * o := by simp only [half4, half3_lin, Int.add_mul]; omega
omit hv in
theorem bs_lin (f g : Bool → Int) (r : Int) : bs (fun o => f o - g o * r) = bs f - bs g * r := by simp only [bs, Int.add_mul]; omega
omit hv in
/-- both directions for `t3` in one sum -/
theorem T3_both {ι κ : Type} (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) :
    bs (fun o => half3 (fun i0 i1 i2 => sym4 (T3 x y c o i0 i1 i2) j0 j1 j2 j3) i0 i1 i2) =
      half3 (fun i0 i1 i2 => sym4 (fun j0 j1 j2 j3 => T3 x y c false i0 i1 i2 j0 j1 j2 j3 + T3 x y c true i0 i1 i2 j1 j0 j2 j3) j0 j1 j2 j3) i0 i1 i2 := by
  have h : ∀ (f : κ → κ → κ → κ → Int), sym4 (fun j0 j1 j2 j3 => f j1 j0 j2 j3) j0 j1 j2 j3 = sym4 f j0 j1 j2 j3 := fun f => by simp only [sym4, sym3]; omega
  have h1 : ∀ i0 i1 i2, sym4 (fun j0 j1 j2 j3 => T3 x y c false i0 i1 i2 j0 j1 j2 j3 + T3 x y c true i0 i1 i2 j1 j0 j2 j3) j0 j1 j2 j3 =
      sym4 (T3 x y c false i0 i1 i2) j0 j1 j2 j3 + sym4 (T3 x y c true i0 i1 i2) j0 j1 j2 j3 := fun i0 i1 i2 => by
    rw [sym4_add (T3 x y c false i0 i1 i2) (fun j0 j1 j2 j3 => T3 x y c true i0 i1 i2 j1 j0 j2 j3), h (T3 x y c true i0 i1 i2)]
  simp only [h1, bs, half3]; omega
omit hv in
theorem ZP_cast (a b p s c o : Nat) : ((Nat.add (Nat.add (Nat.mul a b) (Nat.mul p s)) (Nat.mul 2 (Nat.mul c o)) : Nat) : Int) = (a : Int) * (b : Int) + (p : Int) * (s : Int) + 2 * ((c : Int) * Int.ofNat o) := by
  rw [addN_cast, addN_cast, mulN_cast, mulN_cast, mulN_cast, mulN_cast]; rfl
omit hv in
theorem ZN_cast (a o q t c : Nat) : ((Nat.add (Nat.add (Nat.mul (Nat.mul 144 a) o) (Nat.mul q t)) (Nat.mul 2 c) : Nat) : Int) =
    144 * ((a : Int) * Int.ofNat o) + (q : Int) * (t : Int) + 2 * (c : Int) := by
  rw [addN_cast, addN_cast, mulN_cast, mulN_cast, mulN_cast, mulN_cast, Int.mul_assoc]; rfl

omit hv in
theorem fin_arith (A P Q J a1 a2 a3 b1 b2 b3 B : Int) : A + P - Q - 144 * B - 2 * ((a1 - b1 * J) + (a2 - b2 * J) + (a3 - b3 * J)) = (A + P + 2 * ((b1 + b2 + b3) * J)) - (144 * B + Q + 2 * (a1 + a2 + a3)) := by
  simp only [Int.add_mul]; omega
omit hv in
theorem nT_cast (F1 : Bool → Bool → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (F2 : Bool → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (F3 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) :
    ((nT F1 F2 F3 : Nat) : Int) = ((bsN fun w => bsN fun o => sym3N (fun i0 i1 i2 => half4N (F1 w o i0 i1 i2)) 0 1 2 : Nat) : Int) + ((bsN fun o => half3N (fun i0 i1 i2 => sym4N (F2 o i0 i1 i2)) 0 1 2 : Nat) : Int)
      + ((half3N (fun i0 i1 i2 => sym4N (F3 i0 i1 i2)) 0 1 2 : Nat) : Int) := by
  unfold nT; rw [addN_cast, addN_cast]
omit hv in
theorem sum1_cast (F K : Bool → Bool → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (J : Int) :
    bs (fun w => bs fun o => sym3 (fun i0 i1 i2 => ((half4N (F w o i0 i1 i2) : Nat) : Int)) 0 1 2 - sym3 (fun i0 i1 i2 => ((half4N (K w o i0 i1 i2) : Nat) : Int)) 0 1 2 * J) =
      ((bsN fun w => bsN fun o => sym3N (fun i0 i1 i2 => half4N (F w o i0 i1 i2)) 0 1 2 : Nat) : Int) - ((bsN fun w => bsN fun o => sym3N (fun i0 i1 i2 => half4N (K w o i0 i1 i2)) 0 1 2 : Nat) : Int) * J := by
  simp only [bsN_cast, sym3N_cast, bs_lin]
omit hv in
theorem sum2_cast (F K : Bool → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (J : Int) :
    bs (fun o => half3 (fun i0 i1 i2 => ((sym4N (F o i0 i1 i2) : Nat) : Int)) 0 1 2 - half3 (fun i0 i1 i2 => ((sym4N (K o i0 i1 i2) : Nat) : Int)) 0 1 2 * J) =
      ((bsN fun o => half3N (fun i0 i1 i2 => sym4N (F o i0 i1 i2)) 0 1 2 : Nat) : Int) - ((bsN fun o => half3N (fun i0 i1 i2 => sym4N (K o i0 i1 i2)) 0 1 2 : Nat) : Int) * J := by
  simp only [bsN_cast, half3N_cast, bs_lin]
omit hv in
theorem sum3_cast (F K : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (J : Int) :
    half3 (fun i0 i1 i2 => ((sym4N (F i0 i1 i2) : Nat) : Int)) 0 1 2 - half3 (fun i0 i1 i2 => ((sym4N (K i0 i1 i2) : Nat) : Int)) 0 1 2 * J =
      ((half3N (fun i0 i1 i2 => sym4N (F i0 i1 i2)) 0 1 2 : Nat) : Int) - ((half3N (fun i0 i1 i2 => sym4N (K i0 i1 i2)) 0 1 2 : Nat) : Int) * J := by
  simp only [half3N_cast]
omit hv in
theorem sym3_three {α : Type} (f g h : α → α → α → Int) (r s t : Int) (a b c : α) : sym3 (fun u v w => r * f u v w + s * g u v w - t * h u v w) a b c = r * sym3 f a b c + s * sym3 g a b c - t * sym3 h a b c := by
  simp only [sym3, Int.mul_add]; omega
omit hv in
theorem sym4_three {α : Type} (f g h : α → α → α → α → Int) (r s t : Int) (a b c d : α) :
    sym4 (fun u v w z => r * f u v w z + s * g u v w z - t * h u v w z) a b c d = r * sym4 f a b c d + s * sym4 g a b c d - t * sym4 h a b c d := by
  simp only [sym4, sym3_three, Int.mul_add]; omega
theorem S_H (hr : rOK x y = true) : S v (fun f => H x y (cf f) 0 1 2 0 1 2 3) = (ZP x y v : Int) - (ZN x y v : Int) := by
  simp only [H_half, T3_both, S_sub, S_smul, S_add, S_const, S_bs]
  rw [S_sym3 v (fun i0 i1 _ f => sym4 (E0 x y (cf f) i0 i1) 0 1 2 3),
    bs_ext fun w => bs_ext fun o => S_sym3 v (fun i0 i1 i2 f => half4 (T1 x y (cf f) w o i0 i1 i2) 0 1 2 3) 0 1 2,
    bs_ext fun o => S_half3 v (fun i0 i1 i2 f => sym4 (T2 x y (cf f) o i0 i1 i2) 0 1 2 3) 0 1 2,
    S_half3 v (fun i0 i1 i2 f => sym4 (fun j0 j1 j2 j3 => T3 x y (cf f) false i0 i1 i2 j0 j1 j2 j3 + T3 x y (cf f) true i0 i1 i2 j1 j0 j2 j3) 0 1 2 3) 0 1 2]
  have e0 := sym3_P (f := fun i0 i1 _ => S v fun f => sym4 (E0 x y (cf f) i0 i1) 0 1 2 3)
      (g := fun i0 i1 _ => (cA : Int) * ((sym4N fun j0 j1 _ _ => n0 x y v i0 i1 j0 j1 : Nat) : Int) + cP * ((sym4N fun j0 j1 _ _ => nP v i0 j0 j1 : Nat) : Int) - cQ * ((sym4N (nQ v i0 i1) : Nat) : Int)) fun i0 i1 i2 hi => by
    rw [S_sym4 v (fun j0 j1 j2 j3 f => E0 x y (cf f) i0 i1 j0 j1 j2 j3), sym4N_cast, sym4N_cast, sym4N_cast, ← sym4_three]
    refine sym4_P fun j0 j1 j2 j3 hj => ?_
    show S v (fun f => (cA : Int) * T0 x y (cf f) i0 i1 j0 j1 + cP * Pa (cf f) i0 j0 j1 - cQ * Pp (cf f) i0 i1 j0 j1 j2 j3) = _
    rw [S_sub, S_add, S_smul, S_smul, S_smul, S_T0 x y v hv hi hj, S_Pa v hv hi hj, S_Pp v hv hi hj]
  rw [sym3_three (fun i0 i1 _ => ((sym4N fun j0 j1 _ _ => n0 x y v i0 i1 j0 j1 : Nat) : Int)) (fun i0 _ _ => ((sym4N fun j0 j1 _ _ => nP v i0 j0 j1 : Nat) : Int)) (fun i0 i1 _ => ((sym4N (nQ v i0 i1) : Nat) : Int)),
    ← sym3N_cast (fun i0 i1 _ => sym4N fun j0 j1 _ _ => n0 x y v i0 i1 j0 j1), ← sym3N_cast (fun i0 _ _ => sym4N fun j0 j1 _ _ => nP v i0 j0 j1), ← sym3N_cast (fun i0 i1 _ => sym4N (nQ v i0 i1))] at e0
  have e1 := fun w o => sym3_P (f := fun i0 i1 i2 => S v fun f => half4 (T1 x y (cf f) w o i0 i1 i2) 0 1 2 3)
      (g := fun i0 i1 i2 => ((half4N (n1 x y v w o i0 i1 i2) : Nat) : Int) - ((half4N (c1 x y w o i0 i1 i2) : Nat) : Int) * Int.ofNat (ones 48 8)) fun i0 i1 i2 hi => by
    rw [S_half4 v (fun j0 j1 j2 j3 f => T1 x y (cf f) w o i0 i1 i2 j0 j1 j2 j3), half4N_cast, half4N_cast, ← half4_lin]
    exact half4_P fun j0 j1 j2 j3 hj h => S_T1 x y v hv w o hi hj h
  have e2 := fun o => half3_P (f := fun i0 i1 i2 => S v fun f => sym4 (T2 x y (cf f) o i0 i1 i2) 0 1 2 3)
      (g := fun i0 i1 i2 => ((sym4N (n2 x y v o i0 i1 i2) : Nat) : Int) - ((sym4N (c2 x y o i0 i1 i2) : Nat) : Int) * Int.ofNat (ones 48 8)) fun i0 i1 i2 hi h => by
    rw [S_sym4 v (fun j0 j1 j2 j3 f => T2 x y (cf f) o i0 i1 i2 j0 j1 j2 j3), sym4N_cast, sym4N_cast, ← sym4_lin]
    exact sym4_P fun j0 j1 j2 j3 hj => S_T2 x y v hv o hi hj h
  have e3 := half3_P (f := fun i0 i1 i2 => S v fun f => sym4 (fun j0 j1 j2 j3 => T3 x y (cf f) false i0 i1 i2 j0 j1 j2 j3 + T3 x y (cf f) true i0 i1 i2 j1 j0 j2 j3) 0 1 2 3)
      (g := fun i0 i1 i2 => ((sym4N (n3' x y v i0 i1 i2) : Nat) : Int) - ((sym4N (c3 x y i0 i1 i2) : Nat) : Int) * Int.ofNat (ones 48 8)) fun i0 i1 i2 hi h => by
    rw [S_sym4 v (fun j0 j1 j2 j3 f => T3 x y (cf f) false i0 i1 i2 j0 j1 j2 j3 + T3 x y (cf f) true i0 i1 i2 j1 j0 j2 j3), sym4N_cast, sym4N_cast, ← sym4_lin]
    exact sym4_P fun j0 j1 j2 j3 hj => S_T3 x y v hv hr hi hj h
  simp only [sym3_lin] at e1
  simp only [half3_lin] at e2 e3
  rw [e0, bs_ext fun w => bs_ext (e1 w), bs_ext e2, e3]
  have hP : (ZP x y v : Int) = _ := ZP_cast cA (sym3N (fun i0 i1 _ => sym4N fun j0 j1 _ _ => n0 x y v i0 i1 j0 j1) 0 1 2) cP (sym3N (fun i0 _ _ => sym4N fun j0 j1 _ _ => nP v i0 j0 j1) 0 1 2) (nT (c1 x y) (c2 x y) (c3 x y)) (ones 48 8)
  have hN : (ZN x y v : Int) = _ := ZN_cast cB (ones 48 8) cQ (sym3N (fun i0 i1 _ => sym4N (nQ v i0 i1)) 0 1 2) (nT (n1 x y v) (n2 x y v) (n3' x y v))
  rw [hP, hN, nT_cast, nT_cast, sum1_cast, sum2_cast, sum3_cast]
  exact fin_arith _ _ _ _ _ _ _ _ _ _ _
end
end BookCrossing.Flag
