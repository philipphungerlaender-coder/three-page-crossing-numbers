import BookCrossing.K8.Exact.Data
import BookCrossing.K8.Short
import BookCrossing.Finite.Bound8
import BookCrossing.Finite.Costs8
/-! Small facts about the matrix of the costs, and the two short searches. -/
namespace BookCrossing.K8.Exact
open BookCrossing.Finite
set_option Elab.async false
def list0 : List (Nat × Nat × Nat) := (List.range 145).map fun t => (t, 0, 145)
theorem par : Par A w O H M E := par_of (by decide +kernel)
theorem good1 : good7 A X1 Y1 Z1 = true := by decide +kernel
theorem good2 : good7 A X2 Y2 Z2 = true := by decide +kernel
theorem good3 : good7 A X3 Y3 Z3 = true := by decide +kernel
theorem red : red A 8 (F.zip ix) = true := by decide +kernel
theorem chain0 : chain 145 list0 0 0 = true := by decide +kernel
theorem all1 : parts w p TB O H M Rm E 0 4 1 0 [] list0 = true := by decide +kernel
theorem all2 : parts w p TB O H M Rm E 12 20 12 1 [3, 7] list0 = true := by decide +kernel
end BookCrossing.K8.Exact
