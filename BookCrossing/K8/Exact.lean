import BookCrossing.K8.Exact.Facts
import BookCrossing.K8.Exact.Parts
import BookCrossing.K8.Exact.FormsX
import BookCrossing.K8.Exact.FormsY
import BookCrossing.K8.Exact.FormsZ
/-!
# The bound for the short list

Each of the 249 types of the short list can be replaced by one of 145 types, and for these the exact bound follows by induction on `n` (`Finite/Bound8.lean`): a search through all sets of up to 7 types gives the cases `n ≤ 8`,
and in the step from `n - 3` to `n` either three types can be removed or one of 27 quadratic forms gives the bound.
-/
namespace BookCrossing.K8
open BookCrossing BookCrossing.Check BookCrossing.Cyclic

namespace Exact
open BookCrossing.Finite
theorem chain3 : chain A.N list3 0 0 = true := by decide +kernel
/-- every list of `n ≥ 4` types from the short list has at least the stated number of crossings -/
theorem bound {ι : Type} (T : List ι) (co : ι → ι → Int) (e : ι → Ent) (he : ∀ y, y ∈ T → e y ∈ F) (hco : ∀ y, y ∈ T → ∀ z, z ∈ T → co y z = ((e y).cr 8 (e z) : Int)) (hT : 4 ≤ T.length) :
    ∃ c : Nat, (c : Int) ≤ BookCrossing.pairs co T ∧ B8 T.length c := by
  obtain ⟨m4, m5, m6, m7, m8⟩ := costs8 par (fun x hx => parts_mem all1 x hx) chain0 (fun x hx => parts_mem all2 x hx) chain0 (fun x hx => parts_mem all3 x hx) chain3
  obtain ⟨S, s1, s2, s3⟩ := reduce par.sym red T co e (fun y hy => by rw [List.map_fst_zip (by decide +kernel)]; exact he y hy) hco
  refine ⟨Finite.cost A.D S, s3, ?_⟩
  refine bound8 par.sym m4 m5 m6 m7 m8 ⟨X1, Y1, Z1⟩ ⟨X2, Y2, Z2⟩ ⟨X3, Y3, Z3⟩ (fun P hP => ?_) (fun a ha b hb c hc => ?_) T.length S s1 hT s2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · exact good1
    · exact good2
    · exact good3
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
    · exact xxx
    · exact xxy
    · exact xxz
    · exact xyx
    · exact xyy
    · exact xyz
    · exact xzx
    · exact xzy
    · exact xzz
    · exact yxx
    · exact yxy
    · exact yxz
    · exact yyx
    · exact yyy
    · exact yyz
    · exact yzx
    · exact yzy
    · exact yzz
    · exact zxx
    · exact zxy
    · exact zxz
    · exact zyx
    · exact zyy
    · exact zyz
    · exact zzx
    · exact zzy
    · exact zzz
end Exact
end BookCrossing.K8
