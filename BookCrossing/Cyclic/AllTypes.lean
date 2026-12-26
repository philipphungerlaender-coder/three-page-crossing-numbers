import BookCrossing.Cyclic.Digits
/-! The finite list of all types for a given `m`. -/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check

/-- all types -/
def allTy (m : Nat) : List (Ty m) := (List.finRange m).flatMap fun g => (List.range (3 ^ m)).map fun c => ⟨g, fun i => ⟨uncode c i.val, uncode_lt c i.val⟩⟩
theorem mem_allTy {m : Nat} (x : Ty m) : x ∈ allTy m := by
  have hf := x.fn_lt
  unfold allTy
  rw [List.mem_flatMap]
  refine ⟨x.g, List.mem_finRange x.g, ?_⟩
  rw [List.mem_map]
  refine ⟨code m x.fn, List.mem_range.mpr (code_lt hf), ?_⟩
  have e : (fun i : Fin m => (⟨uncode (code m x.fn) i.val, uncode_lt _ i.val⟩ : Fin 3)) = x.f := by
    funext i
    apply Fin.ext
    show uncode (code m x.fn) i.val = (x.f i).val
    rw [uncode_code hf i.val i.isLt]
    show (if h : i.val < m then (x.f ⟨i.val, h⟩).val else 0) = _
    rw [dite_eq_left i.isLt]
  rw [e]
/-- a function on a finite set is bounded -/
theorem exists_max {ι : Type} (F : ι → Int) : ∀ E : List ι, ∃ B : Int, 0 ≤ B ∧ ∀ x, x ∈ E → F x ≤ B
  | [] => ⟨0, Int.le_refl _, fun x h => absurd h (List.not_mem_nil)⟩
  | a :: E => by
    obtain ⟨B, h0, h1⟩ := exists_max F E
    refine ⟨B + (F a).toNat, by omega, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with e | e
    · subst e; omega
    · have := h1 x e; omega
end BookCrossing.Cyclic
