import BookCrossing.K8.Data
import BookCrossing.K8.Opt
import BookCrossing.K8.Short
import BookCrossing.Cyclic.Exact
import BookCrossing.Cyclic.Fast
/-! Small facts about the certificate and the clusters for `m = 8`. -/
namespace BookCrossing.K8
open BookCrossing BookCrossing.Check BookCrossing.Cyclic

theorem cap (d : Nat) (h : 2 * d ≤ 8) : C8.cap d = true := by
  match d, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide +kernel
theorem ok_rT : ∀ φ, φ ∈ C8.rT → C8.okFn φ := by unfold CC.okFn; decide +kernel
theorem ok_rS : ∀ φ, φ ∈ C8.rS → C8.okFn φ := by unfold CC.okFn; decide +kernel
theorem ok_kT : ∀ φ, φ ∈ C8.kT → C8.okTab φ.o (φ.lit 0) = true := by decide +kernel
theorem ok_kS : ∀ φ, φ ∈ C8.kS → C8.okTab φ.o (φ.lit 0) = true := by decide +kernel
theorem ok : C8.Ok := CC.ok_of ok_rT ok_rS ok_kT ok_kS
theorem geo : Geo 8 := by decide +kernel
theorem closed : C8.closed (opt.map Opt.c) = true := by decide +kernel
theorem optc_eq : optc = opt.map Opt.c := rfl

/-- the word in the two transpositions that belongs to the number of a permutation -/
def word (k : Nat) : List Bool := words.getD k []
/-- the part `p` of a cluster has the distance `3 p` from the first part, and the permutation of the pages maps it to the base cluster -/
theorem opt_base : ∀ e, e ∈ opt → e.g = 3 * e.p ∧ e.k < 6 ∧ e.p < 3 ∧ code 8 (fun i => act (word e.k) (uncode e.c i)) ∈ base.getD e.p [] := by decide +kernel
theorem base_F : ∀ p, p < 3 → ∀ a, a ∈ base.getD p [] → ∃ e, e ∈ F ∧ e.d = 3 * p ∧ e.c = a := by decide +kernel

/-- values of the first function: twice the number of crossings of two copies of a type, minus 13 -/
theorem first : allI (fun c => Nat.beq (Nat.add (ent C8.b (v1.lit 0) (mask (uncode c) 0 8)) (Nat.add (ent C8.b (v1.lit 0) (mask (uncode c) 1 8)) (ent C8.b (v1.lit 0) (mask (uncode c) 2 8))))
    (Nat.add (Nat.mul 2 (crF 8 0 (uncode c) (uncode c))) 179)) 8 0 = true := by decide +kernel
theorem val_first (f : Nat → Nat) (hf : ∀ i, i < 8 → f i < 3) : C8.val v1 f = 2 * (crel 8 0 f f : Int) - 13 := by
  have h1 := Nat.eq_of_beq_eq_true (allI_sound _ 8 0 first f hf)
  rw [Nat.zero_add] at h1
  have hu : ∀ i, i < 8 → uncode (code 8 f) i = f i := uncode_code hf
  rw [ent_eq, ent_eq, ent_eq, crF_eq (by decide) 0 _ _ fun i _ => uncode_lt _ i, crel_congr 0 hu hu] at h1
  have e : ∀ q, fld C8.b 8 (v1.lit 0) (part (uncode (code 8 f)) q) = tv C8.b 8 (v1.lit 0) f q := fun q => fld_congr _ _ _ _ _ fun i hi => by simp only [part, hu i hi]
  rw [e, e, e] at h1
  have h2 : tv C8.b 8 (v1.lit 0) f 0 + (tv C8.b 8 (v1.lit 0) f 1 + tv C8.b 8 (v1.lit 0) f 2) = 2 * crel 8 0 f f + 179 := h1
  show (tv C8.b 8 (v1.lit 0) f 0 : Int) + ((tv C8.b 8 (v1.lit 0) f 1 : Int) + (tv C8.b 8 (v1.lit 0) f 2 : Int)) - 3 * ((64 : Nat) : Int) = _
  omega
end BookCrossing.K8
