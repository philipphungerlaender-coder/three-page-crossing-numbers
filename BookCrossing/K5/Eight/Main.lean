import BookCrossing.K5.Eight.Data
/-! Every list of eight types for `m = 5` has at least 11 crossings. -/
namespace BookCrossing.K5.Eight
open BookCrossing BookCrossing.Check BookCrossing.Cyclic BookCrossing.Cyclic.Five

/-- the page function `c` after the reflection and exchanges of pages -/
def img (q : Nat × Nat × Bool) (c i : Nat) : Nat := act (wrd.getD q.2.1 []) (uncode c (bif q.2.2 then 4 - i else i))
theorem cover : ((List.range 243).all fun c => match certs[(rt.getD c (0, 0, false)).1]? with
    | some p => (List.range 5).all fun i => Nat.beq (uncode p.1 i) (img (rt.getD c (0, 0, false)) c i)
    | none => false) = true := by decide +kernel
theorem eight (T : List (Ty 5)) (hl : T.length = 8) : 10 < pairs (fun x y => (Ty.co x y : Int)) T := by
  match T, hl with
  | x :: J, hl =>
    have hJ : J.length = 7 := by simpa using hl
    have h1 := List.all_eq_true.mp cover (code 5 (rel x)) (List.mem_range.mpr (code_lt (rel_lt x)))
    generalize hq : rt.getD (code 5 (rel x)) (0, 0, false) = q at h1
    split at h1
    · rename_i p hp
      have hg := certs_ok p (List.mem_of_getElem? hp)
      have h2 : ∀ i, i < 5 → uncode p.1 i = img q (code 5 (rel x)) i := fun i hi => Nat.eq_of_beq_eq_true (List.all_eq_true.mp h1 i (List.mem_range.mpr hi))
      unfold img at h2
      cases hm : q.2.2 with
      | false =>
        refine root hg (pm (wrd.getD q.2.1 [])) (co_pm geo5 _) x J hJ fun i hi => ?_
        rw [h2 i hi, hm, rel_pm]
        show act _ (uncode (code 5 (rel x)) i) = _
        rw [uncode_code (rel_lt x) i hi]
      | true =>
        refine root hg (fun y => pm (wrd.getD q.2.1 []) (rf y)) (fun y z => by rw [co_pm geo5, co_rf geo5 refl5]) x J hJ fun i hi => ?_
        rw [h2 i hi, hm, rel_pm]
        show act _ (uncode (code 5 (rel x)) (4 - i)) = act _ (rel (rf x) i)
        rw [rel_rf x i hi, uncode_code (rel_lt x) (4 - i) (by omega)]
    · exact absurd h1 (by decide)
end BookCrossing.K5.Eight
