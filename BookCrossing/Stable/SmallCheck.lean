import BookCrossing.Stable.Small
import BookCrossing.Stable.Mask
/-! Kernel checks for the second certificate: it is positive on the patterns in `D3` and nonnegative on the patterns in `D4`. -/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag
set_option Elab.async false
def isPos : Int → Bool
  | Int.ofNat n => Nat.blt 0 n
  | Int.negSucc _ => false
def isNonneg : Int → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false
/-- value of the second certificate for the pattern `k, I` -/
noncomputable def val (k I : Nat) : Int := Hs (ent (wa k)) (ent (wb k)) (cf (up I)) 0 1 2 0 1 2 3
noncomputable def small (P : Int → Bool) (D : List (List (List Nat))) (k : Nat) : Bool :=
  (down 81).all fun pr => (row D k pr).all fun z => P (val k (Nat.add (Nat.mod z 6561) (Nat.mul 6561 pr)))
theorem small3_0 : small isPos D3 0 = true := by decide +kernel
theorem small3_1 : small isPos D3 1 = true := by decide +kernel
theorem small3_2 : small isPos D3 2 = true := by decide +kernel
theorem small3_3 : small isPos D3 3 = true := by decide +kernel
theorem small3_4 : small isPos D3 4 = true := by decide +kernel
theorem small4_0 : small isNonneg D4 0 = true := by decide +kernel
theorem small4_1 : small isNonneg D4 1 = true := by decide +kernel
theorem small4_2 : small isNonneg D4 2 = true := by decide +kernel
theorem small4_3 : small isNonneg D4 3 = true := by decide +kernel
theorem small4_4 : small isNonneg D4 4 = true := by decide +kernel
end BookCrossing.Stable
