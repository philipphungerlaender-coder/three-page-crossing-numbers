import BookCrossing.K9.Vectors
import BookCrossing.K9.Exact.Forms1
/-! Checks for the vectors: the entries, the pairs of the short list, and the pairs of an element of the short list and another type. -/
namespace BookCrossing.K9
open BookCrossing.Cyclic
set_option Elab.async false
theorem flip9 : Flip 9 := by decide +kernel
theorem ok_V : ∀ a, a ∈ VA → okVec NK a.X a.s a.n = true := by decide +kernel
theorem ok_X : okList NK NK.K1 XA = true := by decide +kernel
theorem ok_Y : okList NK NK.K3 YA = true := by decide +kernel
theorem pairs_V : allP (pairA NK Exact.A1.D) VA = true := by decide +kernel
theorem near_X : checkA 9 (fun a x z k => testX NK a x.s z k) VA F0 XA = true := by decide +kernel
theorem near_Y : checkA 9 (fun a x z k => testY NK a x.s z k) VA F0 YA = true := by decide +kernel
end BookCrossing.K9
