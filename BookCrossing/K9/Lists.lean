import BookCrossing.K9.Vectors
import BookCrossing.K9.Short
import BookCrossing.K9.Facts
import BookCrossing.K9.Diag
import BookCrossing.K9.Exact.Forms1
/-! Facts about the lists of types with few crossings with a triple of the base cluster. -/
namespace BookCrossing.K9
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

/-- the elements of the list `near` with the values 3, 2, 1 are in the lists `F0`, `XA`, `YA` -/
def inLists (d : Nat) (e : Nat × Nat) : Bool := match e.2 with
  | 3 => F0.any fun f => and (Nat.beq f.1.d d) (and (Nat.beq f.1.c e.1) f.1.v.isEmpty)
  | 2 => (XA.getD d []).any fun x => Nat.beq x.c e.1
  | 1 => (YA.getD d []).any fun x => Nat.beq x.c e.1
  | _ => false
theorem near_lists : ∀ d, d < 9 → (near.getD d []).all (inLists d) = true := by decide +kernel
/-- values of the function `qf` on the list -/
theorem near_q : ∀ d, d < 9 → (near.getD d []).all (fun e => (List.range 2).all fun k => Nat.ble (Nat.add (qf (code 9 fun i => act (bwd k 0) (uncode e.1 i))) e.2) 3) = true := by decide +kernel
/-- the elements of `F0` outside the first part of the base cluster have a vector -/
theorem F0_vec : F0.all (fun f => or (and (Nat.beq f.1.d 0) ((base.getD 0 []).any fun b => Nat.beq b f.1.c)) (VA.any fun a => Nat.beq f.2 a.i)) = true := by decide +kernel
theorem F0_lt : ∀ f, f ∈ F0 → f.1.d < 9 := by decide +kernel
/-- the base cluster belongs to `F0` -/
theorem base_F0 : ∀ p, p < 3 → (base.getD p []).all (fun b => F0.any fun f => and (Nat.beq f.1.d (3 * p)) (and (Nat.beq f.1.c b) f.1.v.isEmpty)) = true := by decide +kernel
/-- types in different parts of the base cluster have no crossings -/
theorem base_zero : ∀ p, p < 3 → ∀ p', p' < p → (base.getD p' []).all (fun a => (base.getD p []).all fun b => Nat.beq (crD 9 (Nat.sub (3 * p) (3 * p')) (uncode a) (uncode b)) 0) = true := by decide +kernel
/-- the costs of the 65 remaining types are lower bounds for the crossings -/
theorem red0 : Finite.red Exact.A1 9 F0 = true := by decide +kernel
end BookCrossing.K9
