import BookCrossing.Stable.Mask
/-! Kernel checks for the witnesses: every pattern in `D1` becomes strict and every pattern in `D2` becomes strict or a pattern in `D1` after one step. -/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag
set_option Elab.async false
noncomputable def wit (known : Nat → Nat → Bool) (D : List (List (List Nat))) (k : Nat) : Bool :=
  (down 81).all fun pr => (row D k pr).all fun z => step known k (Nat.add (Nat.mod z 6561) (Nat.mul 6561 pr)) (Nat.div z 6561)
theorem wit1_0 : wit known0 D1 0 = true := by decide +kernel
theorem wit1_1 : wit known0 D1 1 = true := by decide +kernel
theorem wit1_2 : wit known0 D1 2 = true := by decide +kernel
theorem wit1_3 : wit known0 D1 3 = true := by decide +kernel
theorem wit1_4 : wit known0 D1 4 = true := by decide +kernel
theorem wit2_0 : wit known1 D2 0 = true := by decide +kernel
theorem wit2_1 : wit known1 D2 1 = true := by decide +kernel
theorem wit2_2 : wit known1 D2 2 = true := by decide +kernel
theorem wit2_3 : wit known1 D2 3 = true := by decide +kernel
theorem wit2_4 : wit known1 D2 4 = true := by decide +kernel
end BookCrossing.Stable
