import BookCrossing.K9.Data
import BookCrossing.K9.Opt
import BookCrossing.K9.Short
import BookCrossing.Cyclic.Two
/-! The two inequalities for the diagonal. The checks are split into parts, so that each of them needs little memory. -/
namespace BookCrossing.K9
open BookCrossing.Cyclic
set_option Elab.async false

theorem allI_split (p : Nat → Bool) (d c : Nat) (h0 : allI p d c = true) (h1 : allI p d (Nat.add c (Nat.pow 3 d)) = true) (h2 : allI p d (Nat.add c (Nat.mul 2 (Nat.pow 3 d))) = true) : allI p (d + 1) c = true := by
  show (allI p d c && (allI p d (Nat.add c (Nat.pow 3 d)) && allI p d (Nat.add c (Nat.mul 2 (Nat.pow 3 d))))) = true
  rw [h0, h1, h2]; rfl
theorem all3C_split {α : Type} (p : Nat → α → α → α → Bool) (d c : Nat) (x y z : T α (d + 1)) (h0 : all3C p d c x.2 y.1 z.1 = true) (h1 : all3C p d (Nat.add c (Nat.pow 3 d)) x.1 y.2 z.1 = true)
    (h2 : all3C p d (Nat.add c (Nat.mul 2 (Nat.pow 3 d))) x.1 y.1 z.2 = true) : all3C p (d + 1) c x y z = true := by
  show (all3C p d c x.2 y.1 z.1 && (all3C p d (Nat.add c (Nat.pow 3 d)) x.1 y.2 z.1 && all3C p d (Nat.add c (Nat.mul 2 (Nat.pow 3 d))) x.1 y.1 z.2)) = true
  rw [h0, h1, h2]; rfl

/-- value of the function `qt` -/
def qf (c : Nat) : Nat := ent 2 qt c
/-- the function `qf` does not change under permutations of the pages: the test for the indices from `c` to `c + 3 ^ 7 - 1` -/
noncomputable def invP (c : Nat) : Bool := allI (fun c => and (Nat.beq (qf (code 9 fun i => swA (uncode c i))) (qf c)) (Nat.beq (qf (code 9 fun i => swB (uncode c i))) (qf c))) 7 c
theorem i0 : invP 0 = true := by decide +kernel
theorem i1 : invP 2187 = true := by decide +kernel
theorem i2 : invP 4374 = true := by decide +kernel
theorem i3 : invP 6561 = true := by decide +kernel
theorem i4 : invP 8748 = true := by decide +kernel
theorem i5 : invP 10935 = true := by decide +kernel
theorem i6 : invP 13122 = true := by decide +kernel
theorem i7 : invP 15309 = true := by decide +kernel
theorem i8 : invP 17496 = true := by decide +kernel
theorem qf_inv : CC.inv2 9 qf = true :=
  allI_split _ 8 0 (allI_split _ 7 0 i0 i1 i2) (allI_split _ 7 6561 i3 i4 i5) (allI_split _ 7 13122 i6 i7 i8)

/-- the three tables of the test for the last three a-vertices on the pages `x`, `y`, `z` -/
noncomputable def tA (x y z : Nat) : T (Nat × (Int × Int)) (5 + 1) := sub3 (k := 6) 0 x y z (C9.dTree2 al1 al2 0 1 2)
noncomputable def tB (x y z : Nat) : T (Nat × (Int × Int)) (5 + 1) := sub3 (k := 6) 1 x y z (C9.dTree2 al1 al2 1 0 2)
noncomputable def tC (x y z : Nat) : T (Nat × (Int × Int)) (5 + 1) := sub3 (k := 6) 2 x y z (C9.dTree2 al1 al2 2 0 1)
/-- the three parts of the test, for the page of the a-vertex before them -/
noncomputable def dP0 (x y z : Nat) : Bool := all3C (C9.dTest2 mu nu opt opt2 D1 D2 qf) 5 (C9.top3 x y z) (tA x y z).2 (tB x y z).1 (tC x y z).1
noncomputable def dP1 (x y z : Nat) : Bool := all3C (C9.dTest2 mu nu opt opt2 D1 D2 qf) 5 (Nat.add (C9.top3 x y z) (Nat.pow 3 5)) (tA x y z).1 (tB x y z).2 (tC x y z).1
noncomputable def dP2 (x y z : Nat) : Bool := all3C (C9.dTest2 mu nu opt opt2 D1 D2 qf) 5 (Nat.add (C9.top3 x y z) (Nat.mul 2 (Nat.pow 3 5))) (tA x y z).1 (tB x y z).1 (tC x y z).2
theorem dCheck_of (x y z : Nat) (h0 : dP0 x y z = true) (h1 : dP1 x y z = true) (h2 : dP2 x y z = true) : C9.dCheck2 mu nu opt opt2 al1 al2 D1 D2 qf x y z = true :=
  all3C_split _ 5 _ (tA x y z) (tB x y z) (tC x y z) h0 h1 h2
end BookCrossing.K9
